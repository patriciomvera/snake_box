import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4276487)) (.fork (leaf 4374791) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133315338245))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)) (.fork (leaf 4243725) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4342031) (leaf 79716807745545)) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4342033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 683387633859443150674689409028) (leaf 4243733)))) (.fork (.fork (.fork (leaf 4276501) (leaf 4342037)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832446984199) (leaf 65426780774423)) (.fork (leaf 84114854322197) (leaf 84118612418581))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232)) (.fork (leaf 35737953378329) (leaf 4342041))) (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 18144022454287) (leaf 34636831121435)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 708149458509379421723259224078) (leaf 4210975))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (leaf 4292897))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4243749)) (.fork (leaf 30239724199943) (leaf 727958917284660587363893002246)))) (.fork (.fork (.fork (leaf 4210983) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 95111044505643))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (.fork (leaf 4309293) (leaf 61027123585039)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (leaf 4374831))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 63225610018867) (leaf 31339772813363))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (leaf 65425170161715)))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (leaf 66528439902263))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 35737953558553) (leaf 66524816023607))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524816023577))) (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 69823350956091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 35738356260897)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4342085) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 48934106505287) (leaf 4391239)) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 48933703852101) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 61028197523471) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4342095)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (leaf 62127843385361))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (leaf 51133264076821)))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709))) (.fork (.fork (leaf 68727329235029) (leaf 4243797)) (.fork (leaf 4342101) (leaf 846815668756404478836625424406))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 69826975096919))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 66526426882121)))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 51133398278171) (leaf 67626206978075))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 47, 59, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 68725718605909) (leaf 68725718556701))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 861672761804897222335639683100)) (.fork (leaf 4243805) (leaf 4342109)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 53332555735073) (leaf 70925010280481))) (.fork (.fork (leaf 4366867) (leaf 124802288082979)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328745918563) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))) (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929871)) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438094895) (leaf 70927023743087))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084186217)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279095))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975260727)) (.fork (leaf 69826975031351) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 68727732068411))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901595)) (.fork (leaf 137997233119347) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (leaf 69827243663455))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 955748349207967563039883952259)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (leaf 78624276406403))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261243017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954880137) (leaf 101716168220809)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 980510172086854270676569718796)) (.fork (leaf 4424077) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 114912857825423))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 118208171548823)) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (leaf 4522391))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101715094462489) (leaf 119307280506905)) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 123709622067353) (leaf 4473241))) (.fork (.fork (leaf 4538777) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 108, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 103914654638235) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 4407719) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 95119232573485))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4555181)) (.fork (leaf 4571565) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 97318390276241)) (.fork (leaf 134702322573461) (leaf 134702322327605)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4571573) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 139100906021037))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (.fork (leaf 4473285) (leaf 118211393151111)) (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4538827))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4587981) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 123710025113807)) (.fork (leaf 4407759) (leaf 4587983))) (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573265) (leaf 123709085556881)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 1148880899717676649354309533776)) (.fork (leaf 4587985) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 135804653068439) (leaf 123710025179351)) (.fork (leaf 123709622509781) (leaf 123709622509721))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026649))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 141303956119769) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 123709890977997))) (.fork (.fork (leaf 139103053766861) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (leaf 133606166782051)))) (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 125909316706469)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805190037671))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899561)) (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)))) (.fork (.fork (.fork (leaf 4473321) (leaf 4588009)) (.fork (leaf 130307900334283) (leaf 138004481728715))) (.fork (.fork (leaf 129207851638955) (leaf 139104127393965)) (.fork (leaf 131407411798191) (leaf 131407143362735))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 135805995344051)) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 141304224751861) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4555255) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 1267728283084220674327277207680) (leaf 4522497)))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 137998441078801))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117108256710681) (leaf 11677319179)) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 1138755)) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (.fork (leaf 13825064971) (leaf 16643981323)) (.fork (leaf 16912449547) (leaf 9866182672))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 112159850332176))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 117657408552976)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13690830883)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 16643981347) (leaf 16912449571))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677491246) (leaf 112161863598126)))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 12080144436) (leaf 112162266251316))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 14227767363)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 16643981379)) (.fork (leaf 16912449603) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 116562057658446)))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 2465803) (leaf 2482187))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 3022859)) (.fork (leaf 3022987) (leaf 3088395))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (.fork (leaf 3580043) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3940491))) (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 21543125008) (.fork (leaf 24764350480) (leaf 25301221392)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 34159591440) (leaf 2629779))) (.fork (.fork (leaf 3088531) (leaf 3350675)) (.fork (leaf 3580051) (leaf 3842195)))) (.fork (.fork (.fork (leaf 2236451) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 3022883))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3776547)))) (.fork (.fork (.fork (leaf 3776675) (leaf 3940515)) (.fork (leaf 4137123) (leaf 4169891))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327999022) (leaf 30938611758)) (.fork (leaf 32280789038) (leaf 34159837230))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23019814964) (leaf 24764645428)))) (.fork (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 30938660916) (leaf 32280838196))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 20738129974) (leaf 21543436342))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080307254) (leaf 24764661814)) (.fork (leaf 25301532726) (leaf 25569968182))) (.fork (.fork (leaf 25704185910) (leaf 26912145462)) (.fork (leaf 27449016374) (leaf 28522758198)))) (.fork (.fork (.fork (leaf 29328064566) (leaf 30938677302)) (.fork (leaf 32280854582) (leaf 33891467318))) (.fork (.fork (leaf 34159902774) (leaf 2236483)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 62 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2809923) (leaf 3022915))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3350595) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3940419))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 4169923) (leaf 20738310220))) (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 25570148428)))) (.fork (.fork (.fork (leaf 25704366156) (leaf 26912325708)) (.fork (leaf 27449196620) (leaf 28522938444))) (.fork (.fork (leaf 28791373900) (leaf 29328244812)) (.fork (leaf 32281034828) (.fork (leaf 33891647564) (leaf 34160083020)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 21 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 47 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 24764858446))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28791390286) (leaf 29328261198)))) (.fork (.fork (.fork (leaf 30938873934) (leaf 34160099406)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 30938923092) (leaf 21543698518))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 21 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 29328326742) (leaf 30938939478))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (.fork (leaf 28523298936) (leaf 30939218040)) (.fork (leaf 18322784380) (leaf 21544009852))) (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 28523331708) (.fork (leaf 30939250812) (leaf 32281428092)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 25 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4276487)) (.fork (leaf 4374791) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)) (.fork (leaf 4243725) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474))))) (.fork (.fork (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4342031) (leaf 79716807745545)) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4342033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 683387633859443150674689409028) (leaf 4243733)))) (.fork (.fork (.fork (leaf 4276501) (leaf 4342037)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832446984199) (leaf 65426780774423)) (.fork (leaf 84114854322197) (leaf 84118612418581))))) (.fork (.fork (.fork (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232)) (.fork (leaf 35737953378329) (leaf 4342041))) (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 18144022454287) (leaf 34636831121435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 708149458509379421723259224078) (leaf 4210975))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (leaf 4292897))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4243749)) (.fork (leaf 30239724199943) (leaf 727958917284660587363893002246)))) (.fork (.fork (.fork (leaf 4210983) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 95111044505643))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (.fork (leaf 4309293) (leaf 61027123585039)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (leaf 4374831))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 63225610018867) (leaf 31339772813363))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533)) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (leaf 65425170161715)))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (leaf 66528439902263))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524816023577))) (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 69823350956091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 35738356260897)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4342085) (leaf 47834058006599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 48934106505287) (leaf 4391239)) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 48933703852101) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))))) (.fork (.fork (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 61028197523471) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4342095)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (leaf 62127843385361))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (leaf 51133264076821)))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709))) (.fork (.fork (leaf 68727329235029) (leaf 4243797)) (.fork (leaf 4342101) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 69826975096919))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 66526426882121)))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 51133398278171) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 68725718605909) (leaf 68725718556701))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 861672761804897222335639683100)) (.fork (leaf 4243805) (leaf 4342109)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 53332555735073) (leaf 70925010280481))) (.fork (.fork (leaf 4366867) (leaf 124802288082979)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328745918563) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))) (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929871)) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438094895) (leaf 70927023743087))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084186217)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 921101138278638931019851006004) (leaf 4243829))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975260727)) (.fork (leaf 69826975031351) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 68727732068411))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901595)) (.fork (leaf 137997233119347) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (leaf 69827243663455))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4391295)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 955748349207967563039883952259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261243017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88520954880137) (leaf 101716168220809)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 980510172086854270676569718796)) (.fork (leaf 4424077) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 114912857825423))))) (.fork (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 118208171548823)) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (leaf 4522391))))) (.fork (.fork (.fork (.fork (leaf 101715094462489) (leaf 119307280506905)) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 123709622067353) (leaf 4473241))) (.fork (.fork (leaf 4538777) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 103914654638235) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 4407719) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4555181)) (.fork (leaf 4571565) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 97318390276241)) (.fork (leaf 134702322573461) (leaf 134702322327605)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4571573) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 139100906021037))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 1104319288916514748262704726078) (leaf 4407743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133)))) (.fork (.fork (.fork (leaf 4473285) (leaf 118211393151111)) (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4538827))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4587981) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 123710025113807)) (.fork (leaf 4407759) (leaf 4587983))) (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573265) (leaf 123709085556881)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 1148880899717676649354309533776)) (.fork (leaf 4587985) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 135804653068439) (leaf 123710025179351)) (.fork (leaf 123709622509781) (leaf 123709622509721))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026649))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 141303956119769) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 123709890977997))) (.fork (.fork (leaf 139103053766861) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (leaf 133606166782051)))) (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 125909316706469)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805190037671))) (.fork (.fork (leaf 136904835915945) (leaf 136904835899561)) (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)))) (.fork (.fork (.fork (leaf 4473321) (leaf 4588009)) (.fork (leaf 130307900334283) (leaf 138004481728715))) (.fork (.fork (leaf 129207851638955) (leaf 139104127393965)) (.fork (leaf 131407411798191) (leaf 131407143362735))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 135805995344051)) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 141304224751861) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4555255) (leaf 136905641238745)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 1267728283084220674327277207680) (leaf 4522497)))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 137998441078801)))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108256710681) (leaf 11677319179)) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 1138755)) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (.fork (leaf 13825064971) (leaf 16643981323)) (.fork (leaf 16912449547) (leaf 9866182672))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 112159850332176))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 117657408552976)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13690830883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 16643981347) (leaf 16912449571))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677491246) (leaf 112161863598126)))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 12080144436) (leaf 112162266251316))))) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 14227767363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 16643981379)) (.fork (leaf 16912449603) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 116562057658446)))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 2465803) (leaf 2482187))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))))) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 3022859)) (.fork (leaf 3022987) (leaf 3088395))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (.fork (leaf 3580043) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3940491))) (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 21543125008) (.fork (leaf 24764350480) (leaf 25301221392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 34159591440) (leaf 2629779))) (.fork (.fork (leaf 3088531) (leaf 3350675)) (.fork (leaf 3580051) (leaf 3842195)))) (.fork (.fork (.fork (leaf 2236451) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 3022883))))) (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3776547)))) (.fork (.fork (.fork (leaf 3776675) (leaf 3940515)) (.fork (leaf 4137123) (leaf 4169891))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29327999022) (leaf 30938611758)) (.fork (leaf 32280789038) (leaf 34159837230))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23019814964) (leaf 24764645428)))) (.fork (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 30938660916) (leaf 32280838196))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 20738129974) (leaf 21543436342))))) (.fork (.fork (.fork (.fork (leaf 22080307254) (leaf 24764661814)) (.fork (leaf 25301532726) (leaf 25569968182))) (.fork (.fork (leaf 25704185910) (leaf 26912145462)) (.fork (leaf 27449016374) (leaf 28522758198)))) (.fork (.fork (.fork (leaf 29328064566) (leaf 30938677302)) (.fork (leaf 32280854582) (leaf 33891467318))) (.fork (.fork (leaf 34159902774) (leaf 2236483)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2809923) (leaf 3022915))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3350595) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3940419))))) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 4169923) (leaf 20738310220))) (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 25570148428)))) (.fork (.fork (.fork (leaf 25704366156) (leaf 26912325708)) (.fork (leaf 27449196620) (leaf 28522938444))) (.fork (.fork (leaf 28791373900) (leaf 29328244812)) (.fork (leaf 32281034828) (.fork (leaf 33891647564) (leaf 34160083020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 24764858446))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28791390286) (leaf 29328261198)))) (.fork (.fork (.fork (leaf 30938873934) (leaf 34160099406)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 30938923092) (leaf 21543698518))))) (.fork (.fork (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 29328326742) (leaf 30938939478))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (.fork (leaf 28523298936) (leaf 30939218040)) (.fork (leaf 18322784380) (leaf 21544009852))) (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 28523331708) (.fork (leaf 30939250812) (leaf 32281428092))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [304679413665081591523086336,29856974738307892275596510602104834,244597423605448176702958263867608043533,1644360053834124907879560590187592116539410,3644649027684030516660369002515,38944762041267400733681391961640986,180786690887057399296261342489443831837,24502874215652749248897149037776926,4536095224758256227553485590560,29856974738307891843248747082846244,334986226631124635566015799560618381349,1644360053834124851059899494347431228936230,38944762046103104174287087970193458,204715716399240931661029344854877540404,43567269502090665129625028923592758,4753999269073820604872522731576,3169205089899514502266808700985,139864739898,334986226631124635566015735788138663995,140940972092,145237708861,3644650234838908657026756775998,299844005822767426959347775,281815159004971260743622292214492958785,3644650234838908665822849798210,337644682622678749505226878858565652549,147387617352,129130860619,42269670743487100654289191162679373,29856974738307892383682901658996814,146314006609,139865002066,136650199124,140938743894,146311647319,334985983202574757716887362800646361176,24990355211791360266338923818127452,1287211731688800043706501192404475069912759643485245534,42918648374063510722972253082226784,3723878398533872701730916634723,47375869029320258097252,10397551317006367000822953176407099044461141174114772586600,212692057929625910616795628322530791530,39674790119581311752153971198857350,3169281252668872079474821173417,25962752021863400093065534578921658,25962752094399687139706233443356859,186099059659935641976475227023529480392,3169205088866370713557492830444,43162096766047774152942870219264262,24990355211791360284353322327609639,751328401830199965595201289394025873053751355124289833,43242750948432238402841872903016747,29856964834787577992554311409111341,29858083935000943687662457752916305,271180037251692689122488069898568995156,30830530399284353119650688324735317,44836777614926094159851617278189803852988413521965081071268928031399022934,3723878398533908730527130325339,265862476172014914599720371986606068060,4753999269073712500876392763741,265862395022569459364472591800288678241,265862475835286759219624245176182509923,38944454997077333360948870497735014,2003742094175831478059071972453712238383466,25962752089563983969351706162401645,2911758289621937579575088451950,37321971159045143031472553543995760,289791500822561956476607493682885169521,27586176758401615272575240493470067,149533593972,337644439194159096572332202881644892533,244597424051106590845695162835050860919,244597423595537402833829644264231375224,25962752089563983807211123655053690,904032306555553959086944797447808493758212629883982205,42594189297145527381072347183255935,244591987919657472650655796081387278720,212692057454238801643915383324452229506,61511396755862005123869868059853351017226218940065255302595693562532630915,206045106198739534249954757431967027589,212692057454248473050364196373801210247,23447356888771741744569669006987658,41945152189828673927506035142103435,2733473160643470340087429075340,999813279286761791826310117152228161210990778504024463,2693952182760441666778899550610,3268289863133308068728265838995,60627973223472812959078219309481891759312476991627445823534890461886321045,30830530399284353119650679734309271,305741587804222453912633502745214980505,2373977959347879584934389398718513078210973,4476666848432088471460024291742,2674044785497858175912212894111,22392612138036380899976930207601056,29856945022911245589494672979956129,244597423595537402833757533893366813090,13843183454996073027003955143252226653575898961362087469079521890682523114005694157223,265862475865002157194043504385235358123,2373971972710146969380657711216042335408557,38944454997077333451023074685096366,380176407275923842260080016913644009504578146004177327,180786690877146625427060612515202601392,25962752089563983933327306921513394,30506011845625926320801136804270515,206045106109543777467506061348937241013,32453915510862602248077773164024247,25962752096817538833002882751959482,42837340469862738669863241236419008,42999599746691952033254819246707137,43486615319706200879726026239840708,61621824697410654144468824153649783424465436683619981487478293950113419719,60738401165021461979677175403278324166551694735182172008417490849467109832,43812025250645402905723453286257097,60517545321417077003901670786405187219928620731820477884395717675351183818,60959257087611673086297495161590916848885491706039382623926119225674338763,61621824736903567209891231724369511292320798167367739733221721551159071180,45110475893359959425771834543509966,45434994447018386152554990564086223,138791064016,138791326161,138792374738,138790015443,138790539732,138790801877,138791981526,138792112599,138792243672,138793685465,41944676733798531495709248820711898,41944914447302065171209562179834331,5120248157181329974775091892700,139867361757,139863429598,139863953887,139866051040,139866313185,139866575330,139867099619,42269195287456958222492404841288164,42269928198736575439057253054943717,42270165912241880110081633341805030,145237447143,145236398568,145236922857,145238233578,145238626795,145238757868,145239282157,59744549691083620794286570559110432501398735043189636344474087361240011246,59744549730576533859708978129830160369254096526937394590217514962285662703,43893452030941640426186517068976624,146310861297,146312368626,146312434163,60186261457278216876682394934296162130355606017408541084004488911563166196,140937236981,140937695734,140939399671,42593713841115384949275560861864440,142013141497,142014452218,143085310459,143086883324,143085048317,143084655102,143084982783]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15678231891570964463867813375915990225630926823339877215894039863197520299046520021591313582727692242277447116606629526835209329167534387162953533257988337854971866649144728143336358853609444086604984400448394954115521402128361994830150796372915393071751304241517968436119059286334289935625771692088635522574090173192535423423285949473819195219880495860306258694007523765396287449482880982016088073957796156623132869591691515267343397090356244972795943775942980098553018135753539671006228622740367842528821411812494831527122807802742165807726546551493197710199007460416824699163395292767651267749078055394043362375505769151130046076347688572647692351106987614255919198515731179836084648135280488225777955185570058568401485469631397885361751226346936782438542064520191512083444663309929533668460417485170554913759758491603571727000466844619944665622556576431753090879374451181799713520862079712944157997437439493129131885940526174313630857924755042287599484466830565669081977771680112789481173233252902898123258966481918793798912525082724876373252267089259797930330034010231555228791842595603350986015605850128337090793651152930251020606311080928583162036824349671552588564768551781776198270100460068549109168534169802867431441139379426247395347416220238814736471012303867764357620358736817559697724918272644962159264885850656555318145962600931676745751431329995382646803309504966874190445144476380974631517418265221779906759620296468499955798294792933762611668949947189298999027394358169740060594652563333103884197251284658618652492592551906025740777915630994623965420434636837493283897577907422860974601891111852406875379595724595735234921264571060947540336984666699247803820545294098914315145048729039636672992275989946996996605879972785136873818406583221682983396345923092608205303391825260225187683708557108282850296578010959168455711122333049148025313350888166350219397108751314975030232127595520568662350621934893536498899832192363591956145512326244159695947747694997150069973524230436676032299765248003400470255221232219983926544437613560217268714670672925577882019771448722554858658892499344289424021530396577044251485140750773575573648163086657412305632445924239774882127184352585898958692865765665787714874447541424512013841988320869576536967594522455392348870391625943773249284955768188346939871203629045023024095004790057054696838534070395212474474570699800411059642160988942485392613910762140890887426355272865607993358720023855240276264534670110644161827950673950692450443166951835022244489863787858861739320781361851370005481931151183928351797159032850523289936625988170403527916301992330560146027483516666720648827124119799018246028433360307512298364361979269319486473379950285648429761662816216846848618179722116823249514395511785427995146410834041853590841434253797497911067725826473060230236891039400476120555223431849410246474511955414036566251851095773250648221695833418012959202602611627746310465026864403440910488753604780170319699030042713744236841304724288896925785825843147883302272408887311595900666648547957489151538678053229898324494332237353365682584296027155185506813555801543267389228503952061852387616329492509719152973871348362938809280060801727308786193802008519338160334506510081873837710611068135543499143654909847897736467705219048252603433253342287794672417467503471770315543705910729498861748071992696946350300009062664030816874449594779966529047819962065181262122045788930725438528982972338115821517497877184935073341166892960467377378763908524731266488740069379042689966108649660029374735397840096852009720770498793941055720078792148431116801536027600530939943549123551730256112399184888728776863150855884092773752864308415973908291085941855894288424265955516089966)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [143085179392,143085572609,143086752258,143087079939,143087276548,143087538693,43242988661935772078342186262139398,144158790152,144160363018,147384472075,147385389580,147384996365,147385913870,147387093521,148457951762,148458738195,148459917844,61069684989667409041474043684667621388269347965846350563065292012209476117,149531955734,149531693591,150606615065,150605435418,150606221851,61953108522056601206265692435039080646183089914284160042126095112855786013,42269848960903835281478738002481695,43243404621879115461828206064210464,42594387324021037397513925176824353,41945587930209488362755018442871331,8762595218031459531729805416698404,42269611266746657269405941041074725,43487744333112172858460556668047910,42270799756893072633023721590886951,44542112777886345611356556604084776,45191149885203199064922868645237289,43893095480028267547037878207058474,44542132587345121000604190248210987,44785739406633699313910045381366316,44217831937731452542039522345357869,45110416416619516040888584421904942,45516064608692549449367529447625263,156865618070208097541899280269200265776,156865455810931268328535888691189912113,25963197756440607443559670334100018,5473239454947032978497511874779028790647999697505503060457632816337459,37159692081219635016118158491750964,29857420399139886651724736125899317,3644646609242095408873055228470,3169281252668908119266956415543,3169281252668872081673844429368,2852329912262680086762054226489,2733434475017242671953838477882,3723878398533908730527935631932,3723878398533872701730916667965,3723878398533908756916214698558,5070913132336882697309108834879,3763492480381300689683561189952,3644650234838872628229737812546,2674044787859293618926168248899,2674044787859293621126533812804,4753961791930654664802058637894,4753999269073784576075503768135,3307908778618033211142551573065,4991683760158784831759117455946,4991683760158820860556136419915,3723878398533908756920509665868,3248480404358026903089242706509,3248480404358026903088705835598,3347527697054273456135469601360,5031297842006212819711761977937,3446541139975180761164048896594,4991683760158820886944415486548,4753999269073820613670764810838,4753999269073820613670763237975,4575714142308998702820921643608,4575714142308998702819847901785,4753999269073820613668615754331,4833217762395335503453115126364,4734189810298395324043813130847,4595523598870706597417238139488,3684259480983130226464554357345,3169281252668908119269104423522,3644650234838908665829292249700,3307908780684086572792722690662,3248480404358026903089244672615,3248461060364195340917863092840,3248480403177309174984658391657,3248480404357900795702069695082,3644649025913053013600563106411,25962722379003041012127721604518508,25962722369331634563314672255537773,29856964829951874714095794441851502,41216391921713714539212265485668975,40891843652658051479112226904380016,40891873368057206489992155247579762,13843198288144954642385335760689846713825514548231846163569160282137037668586395964021,1269232338501753784280145374108639786889889920920588918,30506011848043777960030395153748600,26611551472501989515868194491077242,22392701337419202919728546404504187,296438451889900381790202472804444476028,38944771949623418457329287430148734,29856974740727514964384231824331395,252563705030931376126233574522846286469,2204283805532168745117991679509460446397435952535307257332091557024880620429433777891562492553,265862395022569459364706811967606887052,1481023850745307100354381416260042961982093,29856974740725743986936147869995663,265863855375867962913309200399693517456,305740289611161949215212099532488086162,38944762046103104066194100110496405,212690516020836410021178806148493480598,26611719851690145441419647567270551,30506011840787713996916018015605400,111910114144229174461502578759848100445240237134605301677699898578306618293557795794326169,30506011845625926573037897893188250,4061289051752983367499366850269412098371007131213615904287611844055495896737419931,25962752094399687247816819930993308,25962752094407951443202838046872222,3961659608259324773984574411423,495762823700344979393804802435864226751780813919231974232679686579262825337505,253903155390880393487528392235268412066,1677031144686099795064038543006562897466020,25962752094399687139712835882324646,38944762046106646003185838929744557,25962752096817538851017283140588206,212686865177187307444816908431369081519,61953108522056601206265692435039080650835712467602625595431413975822537394,26611551471292768548348385963545268,41216391921715633288841700593537718,305742967057593103798700479629672977081,34238985495089327422093531833012922,37159860451945310204367207345001148,11280538137644487117459915507465246349910508161107757503165,61069684989667409041474043684667621392921970519164816116370610875176227519,60959257092552003334222882865548671308355726921454444079423416342733558465,281815159004974888111430989679873495746,101248867491562818833801255342198914292288746921722165474497219,32453905642403350847595833979310789,372203474559489802933572223882201469640,4991680133381362016668612301514,265862476172013705378482625205320028875,27748455804794756830026510030836429,126335098817189116977343860975510663976633663206509220371608023249481300988993134904382160,3114405128404368115794575498863585692045426701708126655186,253903155390880393044860577660962050771,253903155390880392306648525745857991381,196210475538831934647383962920441103879534943507163,1644360053834124851057981014944960557257436,40891873368057206490011954241606365,2308634438760962176933665933857890873119454,4575714142308980684023291908832,353595011675925481313622101479824364257,265862395022569459364706778965074809571,41216391921713714629284258033079014,41216391921714895220887385137386216,25962752021863252519134941309997802,212690516020836418285482280756957942507,29856974723799896564157659196330733,3248480403915305045320213467887,348928272010818129802198241841128772337,30506011845625926320798943149822707,25962128096456232452716146101064436,38944762012252443247225932884710133,3248480404358008888690196353783,88431287059663199562113333663126607758584455467768,5358087406120805716087221326585,7400875637630958613168727943051988740150478560868448676667791420855035,99062616828,271182714529760371142857923549102609150,446096283949101959950209793,271182714529760371142984030935738749699,26611551472501694385977413647635205,59746922217400971327545888563242134888175880766363631749493400242748822281,60627973223472812959078219309481891763965099544945911376840209324853072651,59744549691083620794286570559110432506051357596508101897779406224206762765,265862476172049973448723401007897776910,61953108561549514271688100005892607539381887368973484457154320602324439824,4282233123276535247531950838859133605558686481,2814898825899734948486219871193763530478354,236968727547448260767086522290024252662352056466834517009813836568,37484250253796350409202511431045913,289791500574969112473386983034631885597,446104400660633770826765086,343615741612568149783125404800753406752,29856974740725743914823576639247142,180791640716103037802978328794078909224,337644682622696886934710375181049500459,25962128096455789640779783964758829,285803329829580036330057194135986017071,2236876381153565014705054858490875612946412839013874245162834318148879391102614017757353874227,29856945013239396436858044321010484,29856905399158139304706844298580790,25962752096817538851017280993006392,200727545634048443732645679314963469114,29856964834787577434037588602557243,3644650234838908665820970750781,25962752096817538850997489246409535,29856945013238510993142506262532928,354244615769565360657607717522465985346,1041742300027648121659454734575142978405582151581569861,539746387497260025930386816404320520631783422925687570998591853385,29856974738307892383735682780533579,29856964829951874786206165037912908,3763488853013491957046961410893,305742967166545125882749791263095395151,244591987919657472651088141645614846800,16415090826825700055800632573809323406120719185,353584464743682867896637870471059149650,3723878398533908730527935533909,27098388727737259745465289083917143,3644650234838872628229469377369,22068856289649154070303106226590557,25962742186043669632272908510729054,252563705030939839788697532302248219487,25962752089563983933305310782460768,289792230989307687936742755783931466593,29856974740725743986867969826722658,350936555684355638941192705867319153508,25962742176372263093350481607529317,29856964820279139559226904380085094,29856974740725743986942745207378791,41216391921714895004714603023602536,354245183993957794326849152608494523242,180789044280397931634582743388680098668,24502874167286566609022247913329518,25962742176372263093370273354126191,25962752079892577412450068075025264,25962752096817538760938691644265330,180786690887050145888953636101090939764,37321971167507476194809173950993270,7562635317633862451936730033574106524192301427403692111554413082350456,212690516010925636152086164764332397433,279024077708196800362393738652855183892768768094679448235309665697096830262243106854540157,2308629782568744379888528690664498496017279,25962742176372263003291684005385088,244588337076025294150126596262206149505,353583896776796470836774495817057768323,212690515951494842859830994535776785284,281816538684202956582497904731738084229,305742966938749651101484358611524522888,265862476172014913714006429475520648074,212686864563100137711684613937781183371,34401432877147376757435356195066765,354245183993957793293813470082250150799,455767690506018993347859346,719130691145006717156472856905386041575770398114308450050563806101,86579304663217710071195168515087761245449189934867610697372569,16988766080524446243996007907821745109902395460690850246077839239732263488026630504658427293635485,5729358944267618945899373007656771638060407535410935040845215599858591,162184233775764140360870569237741704097,25962752021862366931282220647486371,55662153553084879745365914217329129859580918509440991080840061548896981930,29857420400348812579478538015904683,22068687851210498055109441380160429,30506011848043778122126993704915888,55662153553084879745365916775358446713859671727544999161199048811926262705,2901971893276794588750624522022908462207922,26286993318060046896767398479762355,981873342138933371907235151074264588857644951395210164,30506011848043778176238367545791413,40891873363218994328232227413595062,281815158975264327168581900466495165368,29856974723800044570442618959860685,76360514103032466211442062033997457713875386393054526701776370990308765971628865800986521690419783618513274835921,289792230989302851790598324310127547346,212690516020814649356425727430185980883,673534499183997206946699371030301095795961362484990939,2177923469780758495919401224712934495097822,1287211729547928504647561370817046115738516938911126496,6794604315927657970704933488049361602234493314261360053154989317166051,1377625868277681462671982195505745148744683,281811021314183953288591506789509633004,34401264523347253393620483181908974,281816538684202956139703954186714747888,421300193161421297059565472271250894520666498210932865303305425914,1377617229999659130609767908895291415958527]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 52509863911301792068296268216381396022638566746967751872735485320040285099460453997861510082816252335414602643777193727552424968100766672108010803099442559060355846055078426786137044339943434446382057185580267775003274269834113103206884083494849460263443486469298659949924975538493600676104986064672852197150242431186757200272681227562671616510255086643540416357010630317674595432378445304526390578836236414927532237926991871709572583306836934777678770513495174910092402413532682285310005315354491533098262841532980546362537017499217168586171498678457985966046644103747059909360419263947352011293113633492356851478989050049059420161492745857949961998574216796531389962122024963412835481926820379812065310057262473436981495244213192445295863477554336183867945637436333146393831185629810828144254986505862435342385278713235482338437082082565355213742544965913253847688714159142679367280298612434086800248579512910762896275018604282734200796243029827444633432179549596485963516245045817520453507667097533635058775336887835466540208852685279993648352395315979238793764988460382438707808043364063363239399567153752675383099964068854849784810487194082674769875629358213348852884695457491428422172485482634446387863828581388029670503031471175803011635959137904860574941821046228113947203648854239645723616446210461125577621704349188289411687115358663104851873844429332848560090543691235207174224484557264929223357909587194695542769617757782112398145791949614808064893906447580636425779636190394983021781325932176048015619603575916003535066295177245453746789144633217879050812676663442399866791512688790517385600436392447433762410325616047763317090456699887857403179536563482978167889718857328976932027071653124331569737773724001488861887625065908867803186411249238726879150198475377746854459418301004129343416808836051548200448054944663070838383474955822184799899115021306209505921348143199307556005227752070634272999377068898978091749734337276824430138262597675039795593491220189379446913445903429758448751059945604329573493387254828099979195898821838373674573153995218132271831790082009932069653064298573044599181911711535074795978083819349304968546245565772793524099828109509158463625728914655901912532942657542590542602659288174357981075816430716028909400890019851925538884775847990479424983808255319949884083750132155662843862835483453561518858366043054480815082375593972660715265240010958046446034323812727136884553824079127091967033208152372755577242602685155656396494826733630757268226630168288701145178572726705094070089106757594287149703065236973449272424102092141131234802927689027606873076452033019432250773121250636001422230400421524356160255990995893902262695308911824336094911463052581242293586765827072979784771737767012111553029507783397123949687794380760794588546298401430623613236103807118258420653138481125973325114312117029143200565253444007477504925081600222842523076276248832502470493988460356096944885393640303093072767603233787986591213149739312737898803244295781924373920331009745583724933053754287328577398417758324053234142858678939909143163251734542718844634570144765399429765785216237541557103872383134434074574186301278539151589043988793186305834889809018280129793398917225819820732736785975906317756192189555290476007614728365087130007492416449363841231456683702569829957276351682225762096812069589235145399611009365057838295579130515298690018829538638140132445083866504007542300848222941891873528020413270693615510548324095647012674384151707068272618865524205785222430800746340409167385900727881940843191623565276297166933248822376484754922500316083878956274654770778294309181815608861409515388474632376290496569384554460217690906282035499886860700190883081462121591759903303663215413751852459895975794518518224566448444845248611672943995738825901292117792905801415896258544199582290399129722659041661731503727823066165677516111422201911924988860349950813193173873167652192775760361617766755327242017157410794032054163626099593778156960817565925301835440753600712541836753351729819982270369211732288659142578876317714054439924202156223718857599123831132642672525334869707042)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4991680133381109799686920508421,119857585710319015125355296985217002404918193132763,271180767418438420582623331999615292694,3644646608061341673967591003415,3050580465614582504431130121558,30830530399281401352353118770599256,30994037522090575153807239197201754,265862394705648344612942549387177366878,265862475835275876673440246468148991329,126335341539640238421212988324381100649159629707986984637765899322310118019064897986958690,30505982130226771129770626296583524,212690516010915964745421159140854601061,4753995645838190659735691203947,16415090826825700055800632573953440793757128046,2003795266946496588838275863450103894021492,25962762000337853134059480454010229,30506011848043777960030401059362168,3248491284690277327364642051450,38944762046103104066176495039059324,30505982130228837633523022038734205,44785739436860976929011275919660415,11419206704401200025327748303118594524987528580,29856974740725743986883362989512069,85178064444127090759227918082405688099050111331610770401400199,271182714648602611815201425556213863816,2177924133907869592566920800272141586535817,199140794345482287699605245233434311203093951681932,271182714549567408672370972777689912724,8440643871188158495342800829033610198147920573705999366262246243402191504661724634490238388441493257394394517,218002559829465102988294573171998299542,4536115777825355249546074101143,54455112777958980425112,37159692092101738334143883918808474,21905774902143333542426947486848411,21905774902143333542429148926023068,21905774882800077508576728058008989,23853123972656866553195402505590174,36672854840491326993900825301063071,3169277632975053047279622985121,3644649027684030461684249826723,25963197755239945819331059543709093,3644646608061449760358647895462,3169277634155644652601455580584,3644649027684030448490648081833,3644646608061449813135206028714,3169280050826692261144004302251,25963197755239945819309065552827820,36672854840491326993900826643240365,5159836853209985630387390551470,41216362206318249093302270859580847,3723874771756197649870732563888,3723877189607836879129082041777,32453915507237153225034192329905586,30994037522091017821621812698256819,5308427139790646515001352918452,5199432795414176724581936764341,5437272044353652465894066197942,32453905642403350847595833983243703,5467009204911340248280034842040,5516497788721093635854842369465,5120233650661538181613068162490,5159874335076400882013458011579,5358043881839388128300522247612,5437269626206829298261298419133,5397684562711358952885683885502,5159816296010221388152397010367,5278658539781617894542712935872,4991680133381109799695511459267,32453905642403350847562831451166148,29856905399158139304706844298483141,32453905642403350847580440816522694,305742966998171982208312261200453178823,2693952182761000181303219721672,29856974740725743968868964479964617,29856974740725743986867969558222282,3723877189607998975727633208779,29856905399157844589160423312758221,265863855375866753692341680591165986254,180786690887050145741343654714395563471,2003795266946496588842850655980383863051728,265862476172011286936547585587996530129,269077612980001067519286093689918767090759645078732493886824904712892067048775595364455890,34059133501335515809171388777280786731930301647070723534733981913547122182917979379156,279011996558138577819347486407901031826537770042549453003494250321525659841282914233357781,122047519106602082881585457265569086092315010897366,87784508196411952777851640084343633197340842180204705323849176,85374101130023467364538696945831889293557537689530516070897113,55635704398676391728602,27422946905149825990960749471700443,26773830569670458128924066040616412,8762595218031459423623622881809885,41945072953197184699051416328705502,43893452080509369971880380652951007,42269532085732840175766247762400736,42269294315407874408901713030387169,3169281252668782003083959244258,2236876381153565016517729519011949286078277116124595060015621654541855887423053322561730647523,253152341850460797010870745434431444085642141261697763074095035791146083147961662344435172,4753999269073820613670762747366,8440643870640845192185504309606141510491888495402731791242427480848864624857039481819662877500062337121981927,37159692092102476203906832300873192,38944762041267400859782167568881130,2221506863867792269269239825649769678378475,2373971973440353332822661843203198518171117,29856964820279139541230102888486382,388070205934956382462776817,25962128096456084878763556424652274,33103021952493062383989320865027572,30506011840789337598651277476894198,229281555211182044794410589973156463592359806074869196584642612490403358693078070375912955,107070290097563491870541176539561944367597178729644164179400191]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2281966167388030043493409824479087593781335313063134232572801375320825486255615863541873575949151037137924219572471627634822740913112437971613392938729837991696764410532234895072060802211444010938400946683462440863659267603841742003757196397767967065706339556785644890857066207490886940223535815341529938615154690248645885227861852192342795682338242525678947067617065174662793489896479563541708875260925419436092467540180657222681272872946098940479657284103926056865781979570026980469061103933552123082986065259328954055452240352372544217805447369822167989858024851359378467985071358608706016711777960821649413604440561279534425440501577117127008169247955033891989216657304712310521972211120717911990870966879528043715433962197807875057646070601099365422854577886179100399473601755074946205052898598178928190347027686935189422719536389335406623349313602661946249948091095482285847987248400843845292699379706074751422104666087838161319553042789453880954410059688727025789676650703860102304367399829109912851078117710179380072957333307229918505947260460108406583035112893495662649195392451941982827682789767779190728480300395648980441348608653258722765555384597416880841526817306218455264471445216195764519546246521843334486925943981406181257176800958297945117255454662694061330832710580908580408795656734366440879134612041086641019313519645511299094805227276924250642774315604895357710780392778857660812167124792204503141317518362919507592708786126737395614516579153670030600706531432609997736587970920799149502112676697749029160598201681224505963836305407423190308557676476056802102877947101120583643113380639364419472897355837357257593648243293374473417829693425810085386126473192328755678286133527621713197530411024651215668241608821293432609755861289587053115085941833233595404966183194272994545421623669908229235861304642183231901213125558079761081992458031241677950400667125422244706115417963760419653661162627773461518338020879656002041622569971481461051197806913120662787470020044090836901007004304754866921059787936005965171948443968075609674620945025122389864198782730190583743105598422180365499449361807289290197775011956485426112585889796840188424831222054561548244299988415751142861750197794281682213196911787820428370520370255633358107848039371778696707454332980038676985907973544263500939386372986312333530422138162823809756436392059043151490409907213202637518892217565716670090408096705586418762966524589058131233909892727146406939524159319005784655359365727563865561502997718577421549004241160965543801516982006915645491393721899427136293125867815771359996243332990552979653628181609698395864649270656413256460720403033861934316622191319351366400754950022613513583127067530085368256198898090470863194925794850332330058700636330290294550301183760497124546166834840518911647883898584855674969911061134363468974607309421981587008129168606175398611403556083268249947695498848457709533355962672638223387052815271635761174260127917624428454545782424612668960729763489776174726296461100740550532349433981274206639966649914438117948455280123834214267096157006923718833773984049687821029114113956957195154783893423504145715512280333556186805207922101605719738118708699459895122556647909865700958559028031481333885303756928919245979284706006533958690737109707540402020296953645)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5279133646005376947520297604610,8478229413857051953381598496508731876206608821999710560488488077652274913811792921980713883473414,63583038065827956744964787890786264568128191338000,244591987919674398055284646012853327386,244591987919674398055284643804702348827,271180036964461581656322210144965105217,99063207553,194750936535881156862761511874672274102826211317431,30506011848043777960028198278010593,3723878398533908756912188167907,30506011845625926572969730588186341,1595404420911676969007388216165292910117578776242132710,23059569502703561583224357057891538744301950703,9321351819491303499392189658481025578274898050702486155527288309987085409877234241734636331026376221587478256,8478221253777267406212842340770241891237709885606918851665426329876008858590837057550321795536625,92605322329188923604477526362259596545069696075417758851307259,1644360053834293267727412465343777556862719,50910691900247436535315177933167835179882273696310882348856279630609815299,1034939117892732813243817557272740246871844998468037556889932058025706138056126653534239790852,60127351070435823495403791928258006238062838461577262971858759909784309038396764145444295569683922794994633021189,8478221253777267435846570928551522591904415528709355280257235568954231634791024448761266593928966,8807608129509460723037408111448584995473447952677189384350027177304580411557585506109195514839334486178076428,8807608129509527480780424545293307668142639830704527951061385554443673806595603099191968388940927736820078349,1034939117892732837672466106051054918363978252404941677980472519873954646666821647428127102734,1034939117892732848529299607348032027570945570094990228111404195200414239584561352820952471311,1034939117892732848525213652184387582994553905968921147781847193557904742544303979871569778448,1034940113996222162278026742324367373444137256750392155883146375347801462381301305694650701585,1034939117892732848528637039698740133447351833532211633667968888739085882475265750495467738898,1034939117892732848528195327932545537364956009157025904039012017764866977735735348945144583955,1034939117892732837669705286185993860251199194106326428066384091822342115837613338722845660948,1034940113996296271024831730788698608450235282147352538509632766683639433091121521771586066197,1030352034990300880231682944526431317275150570281374339540669995614565744493123191712624998557470824142614,8440643870640845192185504309606154176245554243730247660336866871165629390974118589187639747647245411095746327,8478221253777267480319781771760705828785170674401103307278501647443047237469780500521879723382552,8478221253777267361739633816669157520818985147094337080193958794793442948761751677739662408488729,1034939117892732813243817557272740246773741338609794640441585999115787126723533306915705132826,1034939117892732813243817557276031657917157904530750154615438263801561815841340866598646912795,8440643870640845192185504309561690013978424824687596402093530714549973716862512612596488035388206769314010908,8440643870640845192185504309606159603999737242926908140226789153411310013004649791089079097221495782023698205,8478221254772035414400232855188057639869750165514245963590719985767191009156376642381442233997086,1137859782681682866875047485728736685055986759570846195897834447286765552554443321588856009545014139492127,8440643870640845192185503884647339429621502979294616022582028325384813970349129517255114466836183393384339232,7339764534965310485278285871123611921753936466886500369988821045796435785177626038147762166660163008138385185,1030352035057148253826025454761970885168581163651656085947960670836236291190453018924116158495653196535586,1137860329527747009202844609655634036713745483460157063437253218599537659607640675959677371389308662519587,7339764534965310485278285871123611921753869063727216097396720827907024216972729932547767520587610056976570148,1236408551270658867603028179688253544793354419644167058123123595114771894112397248299330610818365270857509,7339764534965310485278285871123611921753936466886500369973853807350069592318887784591292461156642052152760102,895967350459632627597447005752394033417220344693263683764248147937869166705251034535875518740526336055079,40888090232352581692427236532256144118098219215045929056090562186742312755236654568153518242549086677706557626152,8440643871188158495342801193291448135065978439472759651829155672306895800463387336102547902627402104462448425,8440643870640845192185504309598743482534366007223139117296310845063020111955517593089114462270738970798790442,8477339848496753085966150093780459291374890111085335619564994648497766749478370566331560024592467848013092651,8807608129509527480780424545248812744847081475845692691435049608894456346125430749087459330762243822246762284,10000222929514093820080862518322643162201565265213822814695114207968865391147565904859135822719303470746769197,417057295484754026478950810683922284838664758678269815003032927670289874851636,92605322329188923604477526362259596545069696075417758851307320,1075146929900704348978407044187058604782375013361775513050445922812035930709412132580139994541621070337927,2177945402042579981707936028535229224818588,15386816557235698170064884544809827815744134536690479988653993351586191528839630158292690059499422,102286268319,281815159004974887521045105129060308897,27988256159660452214980228390174275241752856398835729460088546175025979053386490976179,2902234423838251931440130062349815307671486,2510167995741372078709286974134359796651976,281811021304280432974074240026029594569,82523053139767097156578249258822314136035344198997784729487380295304798482030868473411822935625476594663378458597,1032623221561869611269259779100632041677843591338215145669693449740701131010455174618798511579093557942265,37403932655677493932873854142027770,21905774922697433659117078279460859,1032623221561869611269259779100632041677843588726842732060866314376493926316960159198902934939850156120060,1032623221561869611269259979197504316935217192342653892156314249974006519205404810132261211563182199511037,319052121980242173304895956288215586815]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 407044032231342432336779940741130679394691122307592615221884513668522014247991258430007217727389240652880023756518955897519884138378183913560446588713930449916514366303245537363247429251488460623174909413623267344585700246506401826804341929090045476272491780541694158815007940376322322991749286225406811976194158566781761453819291422160985035439710376707474273237145622834501860910844196110714907525408686748763517441201974431640978288186381317272847790614529976253330331532228128080673490912777461709894741895671395018500426840152089554675091204809103627600107499198237293566938620217184054395227611626486536331422190459380680788020703501329805170684047680231347191399106172606550663477171535994222110783513830783947137661091083865794552507173998606771221762443647723902117871382935794818414695590004697976824556843739840308973080384944329769803716237327269310869584848446299709434136153291991815816103691941113747467787159400157519768582410897458843046821059505256896223792353780751841527161496888025490586377472402022077124464778657580558755316258527728310389255989710210199969017906734488575756082774195799971294396833883157536416662915680789379483429258872752200480313324069093166650586213486151301674811297861375806976994386069184033557160081305745986250147062291755150935374920029229332135740725656916001477342840029866377091103085461736523323155571140014395301001405934145981535162511557931671424679324365698245575268461608260212971962316381636596796963812620462843210774003666700332129976319594181194100142749283801673412094072074624105029004312333577227493329311394505780740534345717632734692935593542385618305057234306032236625698086473138910470989424321116776355444550383552409134910258256893100157958726465293837924585640965435133478040325497889249793861937070999714749380276944848425412928888755778434086581356695143284828076214259478595351695987681149585544688484400606050232639365156365652908524779430976156546970017048243517914517198459985092423299119165633194187521063163708941080594194997551378782620225707972800304326490291439429869152628883501409480125723120797061368868260828910332550611180196132325142651153128961915289833856980522760809315193129770781412179593004753088227192932856574695749766704794172816025131364720798083523317278608678602922858194549542406096015369206592819040820819188826550050291476891145521924809718889631567166786375728683574612611175720699178383056415370657941412329496218474673111212155354931548742948404906650666149936284591011979431871120322291161147997071005552621086080441689262332369896741197652098539473629769958733751944904030410760804519096378653182001936862514371390103349426271631898717309769744625205323344676708789450499169723669800390807177092476138678102667001133810201623112690550159996210577285123791644251871617899445875619395799103433362109075587679839423044685501205282257548041856344489170108679309788499376476724588469415322205596637010494887210708215670827767448078580034202168739750089372185199961461851070894496292969606691119280252306684861524436078190005328008098108701842864509443877824912830670709024247050)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [60127351070435823495403804361703181725028135563543948915167237214601400485049853499763889937965138578421104253062,29856974723800044570458016686971024,1481023845552534834158399017957915971819665,30506011848043777960028193713592466,271180036964486970131641859677476362406,180781498273245108719594865625443506343,2069001871613459173593639282693170227157160,21905774902142890748511584419682478,25962722369331634455210688206870711,33103358707245695955364507380619476,25962742118342052648240021454494013,138898899253135115585206961428156087160096397270497095072757014681948724509391168415267424094497872349,42269215117469833962630544577698270,11062487351322253089309488979098320861083539942,568963797081648130125786848845408986674311605744054162841675130646394882041092812155712737538464806967783,4660951428153585317342534815532925863486124777251839856967206680602271485906907053846300278643790436139899368,4660951428153585317342534451282508571161923979852732327557411685150989163630746819131473452599236960163305961,4660951428153585317342534815577390025753254196294491115210542837217927160018513030437451990902829077921634794,4660951428153585317339053552922521519258166520557463369329839644162345725996429782599199874423741344292903403,4660951428153585317342534815429168009456314478241840235319721205665307454794859495379780032920048443064424940,568964344695332614979630698385549169657732495092120731366886546571513426567037328691294951128459450096109,4660955911744164781918605965461036520401136299910074161797065629856698021996481780773905876087422496163338734,4660951428153585317342534754824522981432091311018655268732240848027057765527547014727162474303031523477133807,4660955911744164781915621965252657287671099938609814797675024042519106814775630172734365665122147314669033968,4559597732152700545579697946860052671864760792368080814665671760909952659718583811006920152304710098082786821998108580340,8807608129509460633406830142030192417947710675350528483554683905716899409813928344020218031886959943371790837,83575200216852235166536604175045206954060398109733110132349811455708899814720009562898563691150500636009408567799,38944762012252443229207136328718840,568963797081648114209864709611927271038254713765924051716717472817312837236472229039418858884623376128508,1104573713885000018031744626406402251948864477941832191]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5861617572823501937724009404100325214982148223852108573181940385177978418978241764148837539644186117858587881752679891937916542591027152657512378650586235942105172616096330857078136109581516895230053013285761916735989833640969304476154824200158799892570608540313681769427308073732312229446898662569725075796733710804468985050188464602993564698864593400224130662529049660910793746971833313810698288890499457425757004166263307589663870138624269381898754262315640398271450229807337685429583129021122257558424275235832008580102535032999510992328864873470809366302935179745390821724284339581557685991410909481382891863891379598239349889208622630705591129643549591578056106338314703202235737471681404889636688895293410600801330556984412411701843111701513442919624240761702467151072281652491310817892928622890801727985567541582849279419293888759490939688501387648200253196500357376023207885774888587017844281516706729292090701799451421652087406548997596529822596701285457667677432394960862343754172792695244698746010862423663860796082008455985801888149922792433507834641801820806985030048606208512060907475181316931499052237917986979399770317357046580494037199170964351431362407005004330716082089993517910574194357949824546856718290996179126166439251006364109233154759590054486469054646834729102872062342821745856003447095567737195280903699054568499719524824825596676888018027679656794397495403227198650023626316584940982699151731647316199956618556573393825063883308033791577813802702569087881097867913680404363297829824941990723420950658604254992194286921648225605513049237972919932997009407039871178911925752521516868144520045832144358793778551849232886420031372598497361869534844984685812615729527894084536328779273220090805797010092910593224118819967934230200896584978401771321267575565688468123167158478812136688767983192164006883996185689325169119787503755969195844760604730054991950488942251707379792674222599961854366082531831622333929055904161779196566431524688548913435325347126402668047014191078199960889503221731147786083532371512872135575305683526615918884744539101669305613450205423249258741429571040294578313511406461261811565547619082766102969511935866951582843672524696634210204868824016055450626686330227283152028249047416872536767852569831143697004367210608128417200240094481008485779970371186888104192604174281158390456432525341081320046841225667626825761820072304223702758121075614637554611519655022484774811648594239784744930128721129131491824819494277420705856796687786455920345430518640786141372100102351085609589832180434852795553434887103383362819949476844410042247255241273926467526834557642674819047084361227525150237167358328584135314514284218620619192176082489335138369881912047801576461100685211052690836313973762161230911222123704576190745461125015197714576320856463823191854925824784722159623533444470115335240705046355592284532870961698469988750594296760957299052946620582201514999613228084458516421913557401833750409008797344)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1075147476746760331226419665426556140284606331701981157473616721373661777103690597525092448340075939961349,446097317110909466358946311,568963797081648130125786848832743674774272403624498091575880908562907281379570601832972651285661404469770,30506011845625926320794541882055181,184143587934325386236873288622923854919829929988042544443271128192792132709826732841205874585751307332858736636126976625162164750,8807608129509527480780424545248842601249813245129099946169729017453738028812241922283910118419514033217018385,120974352219143707451026935364485290515,2285765244585548188568729507045835171006888943142192666486197149719544780952771436715678374422,4660951428153585317342534754720765127402281012009258199799521103374235272617011600489861895186195809304680985,3733735970368301969457898134043,38944762041267400859782169448192540,1075147476746760331226419717304123234873896419738294948733061403915719020815480361084769327510592382638624,1075147476746760331226419672809202700135406620956762718085358387612070006876834590429300497923322159897121,1353055303008051119527581020855715185626376378377837095,36672854840491326993900829864466985,16714488300617575247801397398772267,904032306555553959090758058844574930838964656335493676,18824324433768419273541641257097773,281815158925745516080961155106438650414,42269215117471162128203851665414703,446104105512724192085252656,244591987909763624186083913830461119031,4753999269073784573876480514619,1121691655155714942023288303593576463768127,495762823700315351674260341500507386547001601916600096834302047679643987122756,29856964834787577992538917440100936,9024147946090807727622075473611911299459689902508081420873,22068687843956943137421666868927051,3179183572912907672899575454291,2040278736770177599026705766997,63216369120715583533289219663243418966488380447320,29938094473203659080596152629402205,26043871829302538359198280382487137,47371563053654512605794,131516928048843310453039278801649394854921817979092171537326412241970390563492319470410715038690646629,227315350190595777524625569851164007014,269077613105989196412767267781656617085066994207890685474446476524792260509028046217681511,212690516020836410021160769756261554792,250569781907624042811965614090527251049,348932491296809660466281005539713423979,40888090232352581692427236532256144118098219215045929056090562186742312755236654568153518241811180885961156598380,14767376979867085314798589668498030,348932653486757012514218377358037031536,33103031852386599208192030580415092,14605058280715915825572039196318333,47375868976516587854462,16415090826825213277970147000060749493430131329,343615416985061271416071563395457948290,272041222134016236046523018,116927892587787329545843521772612853030165166889619,281815159004973679185611436624155253398,353584464723875827563219733036420635288,10220398796648840303856006360066989628597896227488231770996715750305713134894455754961146224332144208339606170,1137860329527747009201812551974395524821218846556412294427586457248535861579299750119354095131293655833244,25962722379003040958084526076074654,2416733410593332912086616513184,34400759436557670040780546606635681,3169277632975053034082530237090,2009142084206316353665429595411869469874851,3644649027684030463883810871972,1077387221488946295516761610399047529204088046632054229821029928976894741341218839333932531704101689957029,3723874771756449818464516479654,29856974723800044570442618154556071,2069001871613459173593639282677774916885160,1075147476746760331226419695072044862129051958466393264658862254651088866773275942345908741491022591761065,16458891953818143886143477998843836195359791786,14318020414761881342623731065165554527955425963,23773307682602680281098817367513705334549093036,4660955911744899055984687064963261896162878749680159382527854276380179383095888011300608598000483361196939949,168167545084268393155125295984755382958,9545399590132410837334258291703767166403844783,96622667439836399293332431592220027511212958646010065918007987,3772263852513742402357917014801373986412277106227981728413157074679134821398518452,33330632668563542202900689986366033294784317065225016193433437115175722738533249850037,14604483842678171126063670352779960,568963797081648130125726095965698911845694457840038653036013881913114342793286452850172841804896021879482,14901702352332299249825190527684489702896419805221824019654661746621130913955739039303390192857215110581339855102636342033626415868517052,11419359161535729140109969975728502133705284286,980554908393378670689491458753,13470597561009150869015588264451101484585687746,271179956122050645967460099145922779845,18323709090108111658644213381941066616224649232050668261593744072609255328667417745488263250713289,29202409380535473655995883141832829742484515164817617502218766251877310656171165883094,1023782637246374174374468139226923248000974142375566041,136925250427841938644420574668698065627,25962742186043669560208717403036380,5473239456755622942945659441396143477131940218890041122475590456613598,4753995642296361760984998615775,134831242798593198850035110392935510854925107665644,38182514079275920826487429047443264315756150885484656909909730121539402490127581440974853609932011294705419098862,8807603649198956252713191712213298851854672540841332263047740097313585019506069651718164101830945378228837103,69453655358316969601916759496229308037822105527872223720583485522229281179729083258414183089445116657,117297638436786294626685437540822718055559859378930,4842031312568291033951814349680901257031489761183794780640591538184978393605245848365629826076364885903082102841038936820,6861676701877318059553838186901631815457909055582918920570156495575802,250567915559458273633900463311363873661,312791456391235157142130376689153355332524459838080818618100486260953240154099062579304981198840592367882236567067532,30830500677841159234443774994193294,7339764534965310485265852425948124956456767097041272911531033363447429459343835289923351453150279752684673936,1676335812055979835165234132060327931390847346025208722,11196291815866810011968004041531986138970037139,25962722369331634527283676212894612,25962742118342347886217193354468246,447606166437992490392351740450328299844841674001001433064397708188,8478221253777267206094258496775953622462463114273509666502911339547925204127952618728858761894824,289791906777763158809924318839562705834,679756758813601707913322310478508333226000153366138308591820468918463379714655045759465675935014125340831578428349358,30830500683885788242436133570354095,38944732330706457938608985564257205,4282233126601633507665166631010172578967133110,204715715923878002532706965746575612857,676028851320972059906689066821611981428428829297580215968766926038205710293570342250159094727886186550178947298565051,4753999269073784576075235335100,69453655358316969601813001642199497738813712672617522575581768086958696820093624366669331846106553277,30506011840787713978870835596467134,3248480404210452950499029425088,137395427066677095457646972267588914289944867281859,244591987919674398055284643812219460548,1372139477209495930899392763151736319777736,29856964820279729855037263354239945,50624237562424110564796753123877885697073172848681127769283533,265863855385767855564563582384811285454,8807608129509460633406830324147994890766288805145799325681568980596081896203755415251108121636296844888316880,40891873363218994328232226607897553,29856964820279729837040461594139604,8807603649198956252716673096322027495639465498113048647249475466406920393051633158604224812136458200489204694,25963197755239946611986586878254046,244591987919674398055266631612733234144,8478225339785099284374141140134929057563711182294843886560514909627254917228272094747016840158186,26611640619901001400292555427683308,271180767448148981525418415401665829870,8478225339785099284374141140134929057563367891319972343557542874955033911635206708238076391005168,271180767418438420582623332003373390834,4660953671999422604095992323195862186177890118873084909999796223535995388707285992495204663765883965478804474,6179773349173138792700363717355626256589307970175850060799]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3129588255957972592416041267171575000257950088090873086038476632639447845474509652282601444242934034280044505373563600278330423023221219658397252993803826047729544493674336329841917533498616958053130787476655174487863979969378571340957312714900864677905591832545488063485447603582238664508434562523288693546767226927433744095369308179051627816758071447493625942969430761766395220405808902855670351362824168939656913514806329937601670231290024722516575691569319416154433335592486405390031204487822929687515925341378208333024189373531868336038577372362100379528259427764043900250088150125160991165179892794692822489349125131408854563882201422276793199279507113224855927275074957624911812748112814500241855660626339060783474296769408183026654976216559757075164898396536457978930491913145581116886977776930385755875616623011130235410264235107449871331595862097727405639184022298288141345658112174177314552847045855519774807711992976232341236389077812672600239683108189577926805311459882781317158676554116570275758897390541985745204845677582428317026676242683194815393778809101338303590780107318577857509671570506645266027572909463216221822899367225873172883042953280919337945031938231178642528823053988337416111383322657303314033106317674004631233063226372701411209341740572049973117673818890497851291829391408407710954497680921210446226909048277891317168387759697393426995286124989615886354568767279386571756651582458318568683690217481782992987748808574147594450164113072295704029785974655307662721890836089385793709142998305662660311536075566463303778371450753435761911681135431786059801683995652507120120191912774030327769314297496787843630170162037391845576515983190474970921800666302511614209700095965322413912578616047470318032029863705295244396757178995282205836914183842731449065933559570310191010337888707774460628933570340246450606132517342259523292112685431560059001662352294964852054561531314253982318944188089565097798812167761618016277749144315939903377719513892703728248688263936962716406774471027543424806906915635247488555672747654019111625135865425095345785960161411881356895165370001791875576505784214926505701558826165515548768681815404720083555240977906398156557657675646805656090230575983700355922698260430103680043368656625163799997824640504560602987829409624454373279205536380314589067906368611164529442313459319453451064007989382575603688096720524926760172904049100519447673701258007060286263977728817233941059379484731888831817229569920422159592058007889818132192821361733315426545509983880467101283481266341755860148741048737392912725578967164648931882979367677091936074946967564728569684697061656190046710426782095079417820226932358825556561291935753888119643218618707222147254672961501380235138445197689217994563316804247872551930177552242157675738716768739594692260030569400819934992221570266512699065559450241731408942198759271137195951865487529745204126118807768686105478373928130828378567302026611558722646923598422176757581544857882551477610993005969980025702586628437117902593772125809602657404623370708575934066196113252870854974035718875595459775314551370287376011777116596717074609776150835354101312494805632843140472780843743815103295612581348682208362930483622465971384920497649489215828167588468780341346571073923008353935359150543270161323747433871196270793874904172813569847747756634623419334878696005244261565188329863290429602349745583049396417122747435402592625982380183204139211104093780658201989500337)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8478225339785099284374141140134929057563367891319972343557542874549355999326872324563124594252865,29856964820278696837386727805328451,343615579333458902830439810956124036369,299517989780860983247485101064347526171631645744910619466147142974,271182714648602610782129703237834251585,676028851320972059906689066821611981428427019273163307433032994537071782999775879074521971327601876598694098818899266,265862394705648344612942549387177663811,285804384990262908855224656473099803973,131243521716394573849903203633244304534988805239885592925069921336221241368021187747128069510960586054,41945241321511058780127383565475146,252563705030939839641123597313348869451,366887454814187672286943430155610660178,2220638280890005413430361565070582360563455092583017889880174276628376629053566352250440686935,364890610667298150696040607894729399640,3248500954916242623680628399450,5473275658257839199901219107599253863900250134232076908111876773551451,40891873363220765341770686139243868,13470597561009150869015588264451108081655455069,2674044787859239593324167929182,8478225339785099284374141140134929057563367891319606522111528106724402185742671825965347325975907,32359594575104810892237610817837604829026347796100426760298556798824499276823333543272,16415090826825213277939922969126644033258298730,354246563187936337726579473214343552364,37484250253796350409202520289418606,10055266896297555155013064183830934522028666101431983336241524784541206457692265095006684040259862976270540164,536890516939954055188328665727260804186389629256197730888697654908541008106200083918288476386654971886980386716228997,3169277632975053031883506982279,8478221253777267206093353429178288102173041760657167978639010706268632733078339828728434285190544,38944732330706458010653372845956499,8807603649199690506409906298313038264536967788977124552040215674925727725488057728874072148183433698437340566,38182514079275919992080821021615272273781422444465823732632631375001654217560686144614573907156811134421744852378,568963797081648124157179362858702581802663450203022572289333690212145250137570463612388237313213361921440,1104537542210353857928270353755960419593585397139545506,8478221258750621305664955613068200764751554026976798900522173558101961614060039839714244969995683,9247955383469784257010539412779978507558688725901644601683565987150683132990756881569654143347197397910527396,18198763916503880535684250723698779866188750245,568963797815975158644947618602205246526588218967298111786022056952613141637818645253131053924990490615206,8478221253777267495118550238694499788479996993816467831684139550573259212751694682045324701310375,80553286997246496537912810668808401485990928708182137564994984,80553286997246496537912810669700877026153173622046812586548650,60127351070435823495403791928075851378499648167047947722889978654442410692516410589687436083154866578324535221675,40888090232352581692427236532256144118098550498870575003152359055023702052458371977945739903567685362139445435820,7339764534965310485278285871123611921753936466886500026682878570030222089933142740346942535214537023472901549,895967350459632627597447005752394033417220344692920392789010828090366780960206790185949576635497656196526,334955235183432349224363921672242332615463325686747750425824125378754167213738985237579222393681792850886310372679087,492563259969010266074347863476289587102206249327750934570093071616538090820456438286810651404862233142974562793790897,334955235183432349224363921672242332615463325686747750425824125378754167213738985237579222387635835515182263373503923,334955235183432349224363921672242332615463325686747750425824125378754167213738985237579222393681792850890709492932020,492563259969010266074347965331072464691430486536552021285527220655984461998682487083313261458131087066526369246715317,40888090232352581692427236532256144118098550498870575003152359055023702052458372140254544005759020877348503395766,7339764534965310485278285871108786914834852450643046503054060541114579849464520762834103404905360883286384056,492563259969010266073480090222950957572403796248383687360191657500421260385791555397146928411245324344627274346241465,40888090232352581692427236532256144118098550498870575003152359053562066567088836472158910748310134341036836756922,4660951425692861327158303347365145542668687474543095859590084994330595871449731852725126177332623546215669179,4753995645838190659735422770620,7339764534965310485265852425948124956456767097039464983619624646755592853206178347395686489938602676503813565,30830500683885788242436133569863102,1366734840804053956537292051786639048023487,895967350459632627597507714153466394155864397437489492394094855711059930468011851077802722818246026829248,29856964820279729855037263085739457,25962742176372263093370275501612482,63885019202873956660026973316566106143821756458495093460145093978739223238579093680376828577130091996918449282499,43486635129164976250902080594812356,7339764534965310485265852425948124956456767097039464983619624646755592856529491805025561761003807792009682373,25962742176372263093368073793347014,454392566466253114336584761975802661962111285350346135638042389760374011333622583309334529685596633080875989084511687,2003795266946496588842850656000175609650632,33103031852387927499872723498966473,2562385144524212933223706434844745992211136825131653466347706823656727199999845040981062563837371376476505151842671500746,3046582858290833409208941512148051374926487347002262610114339218255334890170546979163083451806055404290975283086482316748,204621024028503457288061393078810741833001484197327,12357666999155939568526131598242592529977259321423588458286841174139927985821532565093437047696640995633415439680807286913504211644816848,102246950594742865257729298915414096620040669124249840841563601,4660955911744164781900202880638142754622168238872274044716272955390785263336305835794547331160417752741682643,492563259969010266074347863476289587102210772677240930037743307319390475083257633831184499067856091994473867813952981,1075146929833946595020740329655305950895576511291325672077716108925334694954739587047299802391392416800216,55467842586212538371165132077124348384046787762493424760503221406295789501179924525567430582185828603084559982042,1137859782614925112916348713518459838160803961310058606676077674812243820017993426626888269915287114063323,6770976878199772750386368661758343308599461396788748139709865894323200156295149091464500413631554796325543389,273063303177291468740132584611972519220165693754810289780756378684059127715519435562556894,2308641084900911383697794528023898035068383,1643333276914302235889556854897703359538831858112142820,8826101701845622783144757716771778067864254368201009300265398315789976906775881035586408525973121552414252523,5659153811458561187946185657107309083209150377829984379269200791502513050288305760066709325712006186144225750640008207856,29856964820279730287382827313307122,690814674250312645012962116346107065799193788298760323213869236108455030646527889791237037728995058399400734845148663,17082490246849143670544713027840039478525794156648455559759878246395560107655772652492483892507478261270446132953783175092748213215665663]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 308165471137767682546550335027193037105261180886619081455096191009818549099013325075519980258601332122920574846505027449170912099574079330269077858692439630268660453271474041312348798605106325524374405820538751760364215632110616622539920882798504755417813131462293094018867876887812144360206854518449649433867045576060489582067132861855307462504921377430902916153920533039114543776505959156594398345122893594797635766031550221564744747370533309798390006027254498092387997332679960915585367960162765152735439626608323444938481644805593244603682785647220166567382677246965016557213805017586382678523230508057543137882156299262107959579380508582751599605679696507300394425070599796368278677745195606202810016688659505296133173544717819999939738134447647290145588671238966214218365238079447640432844518045378092835183693939530273514733622116084451498787416527204163545012102151430115465521866533465429096607295873933705335343151082647529372659604293161097653120227094469259032860940802298772037977389367164587017219185598038325356661041812824813516867437395871661587608244245162735273826931341694762581682011228945982217076022407417850106480517402564459634505436432670195934364507802420387134580940853686350751401156407267639150512141101068560796710038944257735861095523254106384613587837946094508978619976960737782099352651959923393907856912056098113867092127577332398292801433337079977885901075023768706264477275357684882543429830595052257593618623151590479581663097194562201577689000902255098945577855585076658586584313829496406112027483990416486376945020728895260598438548034002379431224756839384117831173733392957552841220145955092224684781762670517879970483648855126112299106662870565418346437452605424563571674006831710338333034206855627598308296978367752374787580972715409949760644349441110770391182504687791439789073320215785225891431827714896987372955547519222358582658792566911756529762530975075842633775155414972048889703036545451931028480938272857880082983795440550769111384455342719739859409906197356988580424238226436104726342285057174615207921645881114545521382400202700261352181732631278295452469936906973458209227245936739887368961494576954388738557313758870784271643003983009714777637161258126809139925011068840533888992511662935063316699182013019914577881113521780499072348975039682712453354442993717349644714388566735563329599823546949972415340869930732731387049870929236045139853636030359410760875821583649187447064305510957443175144742265352274449430950793708129593233544988811451936688884412919758175119171098957238988954932503235823197116686313997444727994312295039687420662165352617303899302299339093278468697658634130011768354200847891906240506547779490096416557016607408550188352774163524120444943476804674489442700976777997525956899959761246254640359025066836950101033596644274011807909929883258323127120001144047847822402573740202865247134686834188230750273465453646753225999487180285292621181362350208016367122801274367097896225505378871220535081072629906996996246930658457888940241365208865110867921614507787538375965399171727492095243438377629478539945121833970506540698780041454057718449367611962301933292699032542646434856332433743022644965088962472536507442674360475488378901751096054783150688)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [877157780488672334828135834133506958712728154549912537324553838161,4852200724556402253678710915856367872481117317570852031509621550388860459772102871452299036619890951298874015040464330327,21905774932366479032794878293679710,343613063799636626611550610004316888671,10714344916158707364825774562563932565050718394035302411228541082447996204927627292366877755547249,117291216067222273152038485478173014434154536148600,7871244345200421386330823908793625925208124497295162056319,38483182632078228504776863429419370843912369347543902037372877205461668253048335679774995153810346634971332058763,87771913553172130732838020701376616473484883809016180748157699340256625683048918740862365049483796184,87771913553172130732838020701376616473484883809016180748157699340256625683046500151119179065059286914,26044981025994115364850001570602891,5890273409659585289944227533381610952813919057923105515893043517981330024680836285528882348704712309168250781,217312732224333817822716459640881437398486761685830995674865347910306147511634575923211847273726598078322249698529357830897639337,14317759063947192393405925795826226466360041399,48253119771931322695214960824099623750471897869830599636779510097733322726612243221719623498956502338134706593769,3238212052350250152093841269741666218256791235503471209144853609825741113545862456418472013109658889039688332025511649272,774366586772345351687599596389012477119594942034591657007121190096449676534187143370651655232986411178070508951182819522574893663164122616193061896275435519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8950396994214521124400575346930386807740903560062585472738063092763105233017996908595734512642393491270847880926210890817864186289471698271517300092354806635250538934819901335852126589250968888806922064424405394093768328226803894673089069788396242560345022528411021602027583570476246394897483993949299676515899631563992369545277504568551475519705251787151179187675469605425585249003846482431887599259796214780654016461713460640827738463381182914196478389891593629940818842270218212274597309406185082599221449336040925061066339030632773627463240227691023929397462987474861007892167274413691665642494926152038961052085782213397648004556664114217428602586431153906001557616184625411706889804866364992198541995083644838134785154396913648818479765690321739229407623458275727495342030806260366542719834466151180906699963164457731026387296274556921076376878757074767337503106267173642609146550514758206595791579860340170773664565633238424206578751905170086573904970408117364512391105643544153659228925857548260094472234226059880590860697343640657014903954705514008113564242415649921103806986569759329024152557346353421693277540429395786935852947688333741796188945919142331880773893296992650017688807048216649687671156000490687719931654224627971538348470102036913652627648778248795888368609745218144020037090946981410913009858797444593629173721223220327463229827887132916376310110080992389350153131792817690183621539173094106354948687259583921578282044233599817034866260294354227777502474696593110445540944240325908399863602851192285739429617801749875497886266043735607626949043698076070008842209537310450750090379450731106352667776550311820288224000016430981325566506738845054717533576902273546057923360023775262868508233281221127184432670888926728802180207133986759731182139107883972215754482774505321795448036047008374848389393988360660579784195997731683418495745973755682425336080376490127729695413321568471736253783046087705166547397618030858333487899740577532156721831201290684490230662199153363729194931304821488884879303333838916579408958716509932784295102769217408855078878573333830360191309142384318892896900724177202765416067151592376833992992066198447201970079299973708232158639174916726596908847321966408346070381296007169840442469997801462019749986839256690238461827751001891142918602633594196763699841917077522835009567373195524110548891811805560813443767321263075454736478134395265970037055135943632774884651254040437387490379988318550474370798885227489485170411997545723528778219303208325814512032802778989092825116136089759676423502135938374748212225423469429875554623613883005833376599115802912232811329824272816406191433341519178588649110856789006513022358258004347939743018423137349600124167961179777615719397223053367496719422230811766924996208269076859125858432364043057732348566505555718310013)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [10714344916158707364848391198898512753110947730592795501484094157746170127325012225478413802119575,10714344916158707364825774562563932565050718394036033251250187328029590613486858524470151745741287,4763896745053865220127512961513,249133570264299813289494081938107489255420565742727680573640346039467071381831295449530799664092834412855546186985432956214026751]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 38501172372110657682305431131851172372373668444648250331149037924472342665461761822473374031906964581672444249161442646858481794158922644889307304541191732113517589078350221643862359216706198191353762315289420993484313710294941065254753158885687875173053075229396393463792108560609226062653303371801718381726787768261294489091729383847497137003275956882547913951924642208158603020586655218275689713326586572793658468131485802331237240260977784352438795965263571705839330986205511029966543371727803033309873023260783509076149483245955575505313350504355332067495106303030474699302167343598684742258561063847175895957495993516876658691615638511318267267031105773303799529768898838526008448334757892411698579240791572388341752627842008406594681784192166235729429427960411746357243346200086137593113725789948787687877430396642376826132038282011687883638248179622416313138735295428015024760963221718282038074878664467498445600429395235618105630792217717160944637091613702524043218169158364727034731738224854672645420247579437820624313047613613633530423895917243407681295735395163666753765125717816975467825401289484358171391047770374135229945981800597005894186911707952816883311928853697535959789403478664650931252267334370509192863552697247571605995302016990170195609164490418832784528118894095941817932699127317203657147134222051832013051332003376312955407036323451609202162200952243183741050616430751718163219712807960844543900804667212574650075596769058200779612671937081217470575676020827987744853628994667583115301117939338082598998969096568390616781357013946030360187179264510484424190198627956488260727874683281030549116494538276048538570107072633744312088104496587181312378591232879993476435676850487524964642067209673561764933168997439421406308171159715094081575032572323632286337641109010306119244630551939662353888124139083236187043896343037842658093666784808185379577729056281443730428890179921368587405835545534028345327294714074901785168895549631585536394402271809793360700166480413646394992355324931450826192593132847376627807720467031396893833208780999975944866411652006774677266552650519758617092322715771159751216104378526039325766704573813167096462743512268671378363093318058530907928499412111474975008551819593535935595372024018274845277698031255763516198147345816392214427000971675128508574912661018765255766435282524267990318080501207851547197988805090481203037588466352601474258330589259182493130879203201519103587572898243648921438366488079049596967866660499803561110432496450048420633632376937783640002054025749602314519798011461466527728667357708696823403381440274533507529092567462803260536687225811710160647008268124958002715580024783784630660752574598008905660985332483135571652025099510779862842072199218555738997954624253785)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1307903432148279707620333808906730049444667772709387457805222090991493656057398903620570817208,4035078225666132099681057697597764297541362524627936016526389241486165690493266082572158949838010959045981216531638493881,3742621077890344105022543355184431363492732522031697339539288663890315843221234368,10715882348194818454327592783763063013211252186018257216244,1034939616672985752487077775895377082222090807045850405524544389850052775570117759925244502773,289791906777763158809924283651164087030,10981343295648821125125152275835126579376056459329883650583759570380093505816936548099543961543419,4660955911744899035613331622872987389186466229989275704621927877955585570590942065750764274296204496109413118,49455610277015177761924519579322042760486885628041143769312143341149117074092775338700897347143379058797723100108,1173716204065447361474756780265308443092680489205471186694459871063427494224354470122210422727462812230655]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17745633722080236282834976446805523075959723058150198973391710151459230200542100367613851382342634208490038632206004901108579708862059872024219417701640963416889113249342786994066644832409309056015015829060732867779645818843113252361702790591230122936279385112528393685444885797466329565649913158620601817561101379352764138466506869394515296332262781300898603171760531366081415030084868121262152871688448074211367112401338086037242831843628777711208457455466807968401451421569692018246896925806706428051816094825321861104122598736189625450111069331844273530516540165338312332649324031692068913771743010359694229263993138399543512802798252331675500106820836876991447834904968671516572581244281283651205168696826025222161613576226107104416755794490656418465184675953403465732258399129046838440793350191369564916722155650995814265901193288706311103438474381177542967911699674411095392833757353881824743397431969767494084488772690598606173449605218684614905008452857366797632257294219447595845347768827476435469705984494720464996082815737563894210773557729180241573575069213978150459134541962252722038477876985922966940478867018038217765306495549864577362172306785399491964959985306217678754569267493377661468585817608019120468371192052858112888865315118193542135182369987028048567902164824977993811944957260229636405877591026929002198112159054870192132458214695506764276654144513835569332666987850404248688242384797408332769882726263114992641622266333044066593679234278334835774635340706363334792796914826083210005848756993200545631605462284425659199383908953516910674213742464173367656401519750419729054238965510586483073998772384752407017957750238703898496382283323002433203191894256646819951645496203497860432700955130844757542392201163098809806454527507750890530684783896030844263931723337777991932875465165826954334290291959260293721216267419144112183584661219895482958162315097643111827414879659569875080445259265072500183223586489586987467510063291813194562211675426493672039863314296943610938604848135402852131811500212456008292981897574846220330594348687787302304724515754093964958233653224274673898695013986878355978109168258518160207605446977685728072320222285628701193939967649521331848244631709136020051707943671972096164530954101655074209770179771515272042471494114562171480930930321231328732975081121987516245236028841662568645891755127975866347096396107239107509277639055549606713686069664004474516234816835488891528157772989019677054172345051681596579812137783875021278286687374612164746623791979670323640921263369072975855055123704059892701508857789081452705926526317630535981206331814708555598050155012279470095804519907678923566107817820987358799322546069385527233455622439359295272391599211739183613156167091576825696931003395756568600940355885419578509117416)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [29856905399157844589162622336017478,30506001937268728167677502061061191,69453588510943373377342278567103749169145136952239366676901038980467436363830848937655172316019139659,72151889094237849622254986502089550953476309346851014405987636552559300752919644045900021863702979884691964929100,454392566466253114336584761975802661962099524884999146067604902915475996414696360961787582346536803398984599437681748,1633818245793579967420132530081051922754625857434192960336952880295929622604752905362048033878,7339764534965310485265852425948124955904600416185516271415401173518590336920611952615746099884480728200750400,678712110468385619171857327763530444806970194857389805137277227889559167292650595779264989480779614627143,69453588510943372952316751291828536134647062660624729046793565641580201843923367152763699009259939144,69453588510943372952316751291828536134647062660624729046793565641580201843923367152763699009259939145,69453588510943372952316751291828536134647062660624729046793565641580201843923367152763699009259939146,30506001942105612253898731960378700,4660951425692861327158303347365145541233083794490255886091699909495606079482660215225020892933259826640823629,5070913132336810622109997770062,70273907754908035337961752596392280861759047964438265988009564870470313358492703228237406136566916431,70273907754918976570609216441472519149713081371552631792887971077087127628616729487359225457341998416,72151925796941501508868754015481038083877224795801578608970113743847564104720279268479023225078318624085446337873,568963797815975166602241136625289835870972994129705415554488406616718851003353067313121139795344415106386,4660951425692861327158303347365145541233070307932895188252301169652945105716849875590787434378604077478159699,625545331550389954319671926292982033500804587876151883257159361441739973431185386294090708120985273100631472183813461,69453588510943373377379332940285387518213456414090467187788365479232196544640381922800079579325244758,69453588510943373377342271329656298311008323992818211256630546404352481964210156488590883649463887191,568963797815975159639715826888276845695621520074213654148102295453850806836857390808888181619877157643608,4660951425692861327158303347365145541233070307932895188252301169652945105716849905325527631723993181450249561,4660951425692861327158303347365145541233070307932895188252298246471248146775152025088386990931118980260275546,4660951425692861327158303347365145541233070307932895188252301169474522808580988432458052423497158292125361499,5084119701715686570271008768656189315191435439159804912607674920708700815223237522932780867815711494552855814621173491036,4660951425692861327158303347365145541233083794490255886091699909495606078153026571248031986620973821334758749,9321347339181466594270949113501776426999701912955533467770066814983470458076320356841104201888216071884875102,69453588510943372952316751291828536111609195340065854730149961883993807502870229459063291162136782175,79967838809709166604508193662830712253628472495538408054118051147360398932073010566434851458178104805488880362848,9780047062378746573619765676394681374924379416341374551346764334808675651263022730352729918294893745613677921,568963797081648111225378826582659367826304174132111314220178211608350351255919641478758380952230748595554,38182514079275919992080821021615272273781311962586276980452892968950461947481731494475516414756760641421634020707,75759250501384472633430338871375566663487659819736934310005240264849061365567078911364693872490440661926391424356,1191613656427102783389511610013704184496827013724124548628644025918318356913166295537406134827048346166630,38182514079275919992080821021615272273781311962586276980452892968950461947481731494475516414756760641421634020711,620619780107341603640916986545874557717940457774186572497646321552761353560533907598072385966411990267947543192249704,38182514079275919992080821021615272273781311962586277382162848190468583919813624985385372134738226899197955777897,69453588510943372952316751291828536111609195291020011111735011038173740271647588566004194100834837866,4660951425692861327158303347365145541233070307932895188252300073526717107539661222827162897166339335528752491,38182514079275919992080821021615272273781311962586277382162851183623981774993198527778192609122396451270010447212,568963797081648111225378826582659367826304174132111314220178211608350351336960144583021042546203034756461,9780047062378746573619765676394681374924379416341374551346764334808675651263022730352730951456685858859623790,4660951425692861327158303347365145541233083794490657865843963774320523237831452637016195721726767873187226991,824295518709942892858091076000479322884877152177642024905776519452205638919361057229022026543434077152624,69453588510943372952316751291828536111609195290996060752627400248598338895468763574409043559990797681,69453588510943372952316751291828536111609195290996060752627400248598338806334662156208556372446520690,568963797081648111225378826582659367826304174132111314220178211608350350931371377259388805042477149037939,4660951425692861327158303347365145541233083794490657865843963774320523237831939523795080882088706215034070389,9761699073450826001526879109232264679398006896428028326918708511575489986135771170714595324536064295626188150,9780047062378746573619765676394681374924379416341374551346764334808675651263022730352729918421003332615251319,8478221253777267206093353429178288099561669347045417572342211944408927394722132691456083842147704,69453588510943372952316751291828536111609195291020011111735011038173740172606339465820049265349731705,69453588510943372952316751291828536111609195290996060752627400248598014367009166243746110809969894778,100622011561272325788341195800839761094345355490434817493157790106802246811328179942047853072909182331,568963797081648111225378826582659367826302527823839729685523662836512939284637943592712012189557032330620,69453588510943372952316751291828536111609195340065854730149961883993807443435808651335398909599131005,568963797081648111225378826582659367826304174132111314220178211608350350931292139423549288212605744293246,9633263150955381996876673139095347810713399257034604583989404267231437989732152630738947770612813639121479039,38182514079275919992084897083710819366738803423858635006559506625552198803629499522567425115667531071461072676224,655096535529137492824131122485909194781724446683450650298670616921222107417531922455436992152345098517328589312075137,9321351819491236652007653658075454585532991615968753627029042099184469568714701683888729146311214541505144194,568963797081648111225378826582659367826302527824035931027333210424719280305416283368545874919307507508611,76360514105272210953628029806998247070545808098961025842302261677650029435333805722134831520658248558515343959428,69453588510943373802301091504034505611401332907136506343056475100170286428331704644142772414960477573,1508504272357902779361100048613597720944489663259715387974467916765127927956730046450515627690632222103755276427636695357974984631686,4660951425692861327158303347365145541233070309580408835009526259605977445989863563308520864975847666246329735,4660951425692861327158303347365145541233070311225913392330732301225712404910981289819351964114886609875346824,568963797081648111225378826582659367826302527823839729685523662836514268918281920581618324460168907171209,824295518709942892858091076000479322884877152177642024905776519452205638919450191330440227030621621429642,69453588510943372952316751291828536111609195291020011112181151168049870769664841255162419544252851595,4660951425692861327158303347365145541233070307932895188252300804277535772990958065392750041944457585484735884,72151925796941501508868751031480911222275317830041856543456838175278084106913595265656042728316995789972530374029,69453588510943372952316751291828536111609195290996060752627400248598338895478434980965960593388447118,69453588510943372952316751291828536111609195290996060752627400248598338885562824670382817575396550032,72151889094243864628509958862500259562227436385597454874918543456758894276106628905605101300769089045604283295121,69453588510943372952316751291828536111609195340065854730149961883993807433532288337052356710406137234,4660951431707867745108959735212391891962213538412100294104040505014070508829405800762760308037204240828048788,38946198060175452638221048838825365,13384328711059844967819551695275872708304099046981118016774181379180090697320157166875376309347742,44217831929270890320183774146864560,563979396199975259647104400449994398987938604006630679197012371902331602660113902183014324117079085472647910135014835,109644420801002249976377767487699949226427179392875308758499240655317936297678104264694630268461491656,7358117004203735438068789089669671720191309405242245074346654093476997115053300938302432874146519806996751837,30587111768641968197348766554432990,109644420801002249976377773820521729881273311048637763699101613221547620371955404128717002722045437407,7358112523893231057358738810955677565443382034015828107386688637206268748121904616424727725022863794299315691,60277657795733348822017237189939051750745572998319503163310293932314851542632141472758069918015630119817405638135,60277694498437000708659520222573950731807206647744471448180534801389775923778026127375296954686240758837903730175]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5190157544896472884915570884081201184617674400250555398490242976989794361791445883048006768649118785806981241162379320442588581354748704536209307931228774749408187721624308707733450071107590250823111025823808317289120923963877671556699407717794884567239558174221801500923856260825989019875502162307191570146831408161397328317161718786136354418950757468056386352666217944945640688056859982999754290028370548309808764559095179773221049975454220431338560516218485531945562691522164777537915263894939462339651966879934891060954497956720376281282979281979797367596602597622827391975372636616587846857502093956764135197816050885583786608664746634323640962887470466522544786566414736757628051298640626428234751358368492081344449211748733022562851028908759494431307335413136898406950398239309102237048730802572284890625117244986726660458271108686715657524051436899520479813167161954340873775105597268191255417009539484338510376808470177399206008631902306697274683225627134305072589029534267604637255655280131129471236926830975769788793199289190318180762662412107954087576734860791879638916777520736538297964824025114038379334134289797860760661534944665717930524022864458511136554330175548225351460713193547673490271066550841582383452945935336694230078995914757658135521930254629130975150410547258416090569647131315957597542121125103740022124389080311049362808347722755684475387582645218753902629361233621112596775080806295599702259977496072593418784035607373477003447158210734522734474327747376364471701117112083440774235092207798285197058101005953708037759063392472740159684745309072859167767887489429186594655731977896438764014621893038390953896577718314928748850759210442296921131166621466318295770237231330080836578109421607314876714762184056147706982444439119610960921111263483303400336217627191488435485057435443268147768314640587934361195463406042803005072133453062097103526386348128508379894912309675910095164031665564242436072422218650325243276735066692011726673936983269206567977116767393556728961263611529378923774789463603208873359647834981847575116567575910398731463581554874252146978032621247723271771514645512230347373801240663669187425774309364069288646564080488577233900911781696279977779592899480229790399550466796664001775665875554895840970036362305435209211312284383079663195159028466615585824111654331846721600574592966436711323972578992953358895733633679724305525604676038611646492253429235006360216557680553859604364881692155143391064684288105491326004775197113267755320464116016785890656512639503372428675193439941325650576767866586403846633571397112583113743688897172067443314731960477489770316544398759038820855752784800688358869101459631200013441647636139880521467831798911483223790035488706427052002828146516234871064315169652974913651136134791896406217725072040051428143604266862238093863860436552026525419197992434995834118799817427970228021791851244020853456973897383535507470425151430385289465144839753648077895460483283465702067985561042911339076074915246455025244687996294935422895857058083272496115333092905705416942732830526636703945327142015831577939772620786265969703861454596088876268583514054379878870200200008418546434227313850074967293577180)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4045165139252409086361588382575959868902418328371289348576173091198922382746459828633257947806706512772139655851919124031,38182514079275919992084897083710819366738803423858633399400768034496700734926597706321600128612564980815368398404,898207095201810431806486678673551744057971921459182316886883799855243994481131610371230962202195490088577,38182514079275919992080821021615272273781311962586277382162848190468628521304022046631655206174772176129490003617,13384328711059844967819551695275872708304099046981118016774181379180090697320157166875376309348048,69453588510943372952316751291828536111609195291020011111735011038173740172606338875488194716193892112,493794572662647593548863802075946275767179264044982728000953601075146600825974264706500654670034053487413963232749418,109644487562831274242234067464913006427754200130703289628923967337099354294038379708395498330094938036,7358112523893231057377639097412899868903449801171944865517157375585965397216470242234603474388247107036358614,7358112523893231057377639097412899868903449801171945184288203958694703004155617171899501046956619022574135267,45106196900881770295019309300707301455591388602130828243623279420455565767826038287971590726072961839140505515210814916871937182853185766166053011933531014625863679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 784203884428374048550121457192863097647742683137378131089662960162103789306363938191912580111997180656935573944084445131426111739308197956855499396075710521445025490291161934778195552850788346350084396737253191409419355199371242607543774689670268295785556722840792788608648831514419551443364930805998143320783090726511299724945211214461452238065929589015407469095653481329042678833201538399526388035546189696326923971142378778596194829205900130111371177866177345593322048998451108225870642469179460046901706554433139967846879016426549253528531191566108371806580698709192599369034847845308552200739500669059136898243692868312026963138702455881740535332520567537170510840161078006068978598248659972920359560508142556600430731805969491303314524529742721403023678316131770191356943905392162433080959913029771046863486472433886192616183269442120367270464443290156666626868465233085240034230100625255706715523782833784134637301619819334657867952727945604825634133637761060700777075667492527524233711695926803328542869835475942860948337836441530980129486067927702774571786781991789240490908495441270615753909066832216365946089823656483846497690247879984482738032821982331275791161634144556186580847108329855798666724084045186539224130650304176830833777923104510010435242399002824097025929581840701865842082504309590801022486248002182239090670551957753170470119974056076158488236015129926873927860206787200965518332249317331047729637553694368819365127900452032507815546866983468451565518437366927332704233062943891992819615462183097823549802359547893250395148715248976431331644564875778645340840233960386808202209657667922364075123927213696824032206538717068523486056773342445773179390154531346581325029456183305107087571747146357948202628232909829343949194743535480180822315910285317340724098947905449844959018219837506701188224231743605074117134953507820787883861774085957416254033510492619609615220577987042013639364587319028119999993673582497816129799438255276291150466069257043703885453383455366699632705227335624529817562329512824959159596125459951354023552505145191178399611780742087804940589859038005401573638223478437303401564463593751532015786398810883025320002039298454519534434705513958100573098578291096915627116405439433096148714736517824890619244632995159565308899767204342431251522609010900250472098538267434688975081458046615652447926074997840595123936385704488591861747463928870386451268903885075293617246453762748004762971966969006667836446236690889464788431167073292005017951794332350228295252485196582719909022714783069078010341098718227973035073356406667838810675357256670080002104847453159911235135057610358029041739213812714427007251822376291340343072723331083429899112054224112938074902471298278501660894141622760319983977142577800638467394210149828560573981007088289857946474306954656302404662712412967573364)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [200601493106978071275697255293291165884733757073628,1633829188361797481423285119052230555212902715695937257907004562888194664019532776609914399179,8000292136370451080625186228433535842823341493136401004650937992712051326253898648316621031189304352895510989,10073614885226210001190434935088729806245452122002225806229097969329975368382611412474860822466842645070195158,1247607274981547888654297651375364944897189319388892292671558053728404075374212193622596643407812293634519,244587769029901062874294101387013302744,8478221253777267206096067748170276814586681813184039082588662947450530051319673730893292660435419,1112347978420169043338563022819429745983726806917457577744152607853473051280118579826964670957,38182514079275920793112632108502280683597229324549279875304306035940268046879202137733632363363893851783549790716,69453588510943372952316751291828536111609195290996060752627400248597770879052672733185024058313517566,18912295193425392080426634719332276897792141823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 548998590138109709464074642055662102377604744761240282044133230081592353776146352209552397792952287218937596312512975706348437325323498359359352771157897330986661860227481826110749290867870193949777775472752706532145088242690991531327476652065416029450354324029189472886690154495320618092499515742282278123181998363258538930261464476126023431372023063672729649397846512613539586950184281729835163908056748416797961493142957106109217084767009785239861423260427317586249879744551943984893623516363253538021680411061995788038863506600564674829031773082646306285238808380083937530896496115105259741741048695619074991845159992800203223510516555286337664882647220562136758651900007134272446057536102415885248326327154545224666535875150957032668609980384285284905187354579397354850450466983345474447833522330506422780803973654498232624422361802869251665442265911765813461205041415175729571761005026123923395065545387451455710037679698987558747076833749722255382400095156275383756499880385998564424057721387579711327829996448277657265613850347463291437564091949131015506304008802177027970227588716228012800837383449137960872592716651864345113362982842024948595119920628997091514568590350810885252388550883260641345859468014031311386238746627814571398002196657509732120219229698579914781627834808326827218111403449944393079288875125282145975331031775926180882358287871887093276853122001669354730367813062808456561586663281229359706896662644455949592251612568259207897808119727824668592306145364598851630680836109980247059472496817529562472717144401013143303688125990530653260520748202846156343593612507843218701929013594779269218548833362686779107469651070971238007558268481474933090039199294211773191696363745986518818393903382317723714009123944901587118881466311787337526205419782212666575988453778026708898617823607285500636314091948118474810791606336764284305638964387848003263446606004528142394606338939733624997162148199514033590258059621210492811505776377488322498283342229040529156443602887654687378412464584992308404400459850258608565639353172432677522279434912338505886499782269713393483560686402137563789539909794570663671673274790008548827874858354620367163572235626855514377979359096407057933184637425831261061059537728548493007655552174262535789581035888051726267098880250507298522013883222538184912250378618957998997143178091834775413119300334714538543828995161614994393381873830043949183913559206957773324993257653290414000547214870128151179284474106323636690237135170780795297244612541474558441117922562015754679004299945894188705594422765636909520083058741833511525656813734686241500480604132489724642255429531515930460081055667535206196173785146307819666039330074837523725794775502777258459590356957372311675883972590401317189781163334470294473876390165395311311870583810925815062635809986534745089763089093082997255855729001761036)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [40891873363220765341790477348547149,38182514079275919992080821021615272285541887791453748263631442665532156012695040557959227160009904029972455074382,38182514079275919992080821021979537532363928264798725834636817802008385107577374094738022871849735991961067825748,38182514079275919992080821021615272282828010699954149933391497704391033172384025292358276440335116915782107376214,371894615992552173485875525842189066104806779604058678171960111356128936715411008371899983006760877346516113622674007,568963797081648111225560981446745907759131700965387659340360717439649723026961571627119986200479529019994,69453588510943372952331576299299719428584176630893948014272988933502971433489622924556101594669754976,69453588510943372952316751292380702815501011372828949596402758295625788948032410456810184978563443303,1227449572301947650758430686502799624271077404959958903349795461269495359186934493572366647048902277180008,8478221253777267406190225704435661703177480507143788778872317423935046321093264238207048012114537,40891873363221060489695656701373037,8478221253777267206099686250958942945693325115490323259861575248726287083059199679560836240747280,568963797081648111225378826582659367826302528024952226417015060139194056778395161561007386011422521666323,1723345525675856762933772135197,976598161178033579177879178268340658335574799452974661994211802781648517093708089429682017567400936975139,1034939117892732813243817557272740246871815065452824922251190914039462653612501855829013670692,568963797081648111225864523461155625759758974067837181795801608157581159489604964252331870183123138489125,568963797815901824352542576252497077753222092340390508309221070557976889445034102608737247417240161200935,1128900803646213897068887152682257660217350680428035550898557956909626317732311528401121887637087352630058,20991059103942352348966362275413363655748810457906626187380970553459046688196718355658052976109816744928914139789097047272235,72151889094237849622246837860860976599344593408715128746522590578162664710095478617378918090338503764340730080046,991017241000070742061854815581625585675056,8807603649199690506409904780536266350288729461352488617864873837553344338684264555823921832953903155242969909,14117814950912217099752876686814011,568963797081648111225378826582659368001548763982262436507295054525470883401106819158291572780600173636417,324955947729793464295933831197472920598399812323902798124242618503098465399647568470439104675781826668532363753791297331470609219,19262634879966023104197985826150624801206313245925260221974447550794936649073693023804070378911715702379841122108920767785316996700285789,244591987909753947908883960213991238519,8478221253777267206093353429178288099561669347045417840076380232294440270016931097699465356749697,12282960395663125706584618628032197399212079527640968932270238050146758653632366022499044832684979,11539956782058939905039271088254533344643490400114881596155010553697965946512536145161343593253549379239983336785424342695522095142644661,38182514079275919992080821021615272273781311962586277382162848190468628521304022046631655206174772195920699304886,826535263452120697068648518281047767162998797674901224304172273995789460720478516186942857469388877048831]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6531368144040834125037674227052509953303874529965647167946650272395169299316042071601542431477484941089450179194596244235747872739461416765085987797301104217797833347197897123106045286591719332219596301068072774890567208285021570957126120164860253673890980508018896834299842577125416990106475124228355451279220025532541308710203887134751044400177703096621004350418861897671929829990791596896250568772883953366554737065929337025570655862664917407629068557544812627402692154146920256336618420431159513449701241935939708283156612009139618440108194627653043393584834223794046592931111185193120941920156163318009719874220556251607939370010490784218229733831589163403743132662196333023242353076167984121931846738288413727254613672545120878559999129081845033581356127249115895315514412082647437962747372017936313931706374134683186603270358011950600894848157277140066768237310650652625591878307846834182220337232569325446962797005354032703112340011896423296630758441865215998553202194373368392092532732251148746843872374968981276734741774442173141010609805979546094336416213754677978930825403849045418786331118817235774322070092142048467500409281597730895779336610366436023850523728976806712268814170595570851367291143817885279172847207121988878910883440862080365376863540909992509888525327384307298762252929089816828881343331695481638555953579712348467138411469435283354461905306450062810418455751895894950860057723830845576111847727808695675365481753105960970855358353190574052607770776949461984689323427292143703018940902090494615767387131238540715076932261286095595198741798944477190725756943107149880701003990444519274164045473858739014711174405231335112975656480136188540861477090222904873364029862668771442431919464862523669191955742878888318266864665141403309446407153261952834083181714736854233922981712238645405785683890481515940872176140712443553423362077353875012556070059859512115028202195317890411497782461871013295511686551989031323630340637184771644143988286226775741276768429233700113736466658051011697373746386772358035483343474860719971469694412611505010955340052478737785281004826004935540273447721649310200093966755483526083630589177644753072764732725357793050886560818962264086537274280116541980709132502755578358166833850569494616461709879442423649420885407353411753573461097150987898966211605357294372356316412566451805485727222921278683356050202814004258067121097441425993127965202113290860516234869470080523705020858635732048145746388330298390180557157164777172238178400631495069224036516941765072261177431632194661249886860959749222800477082381335937054405202177425097274050397151329707286151427427009000193991514354098782213009243723377412387560381792577404322659153417907939792524998116626831617498889827710117010171121679614778071284381459998018916456190567005268482146260113510182281098810338136991180142002971212054707961362706449497679235283414984607923432378315616068093976680301822801056376999850133038196281451861018292675392127192837645610208663638174406572083899980063826387726421056934893406838190013506897795830007107513957061774653051373058370866647749167680140)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126335341539640235991676947909270049625063975856384896819922505980861609336738250829704450]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 259 s14 11264 (Replay.Compact.unpack 259 11264 16021032813933193203153244009506091667680604129224030169196085629918526625486024086671739880473690668122499118493276646706230827043362922647841775901564958721979366720450427665267707233114253602311279245543483062528437996434553895501906034998879072910450154500989986500769409142431877695275933556721621731384031688158695142895368330789215499743765121767773567445965813665583370075331186059673880679573692615149440492144369643270418950149910452583477255288214814834887403117324991841998143577625446804245639317764138401044754213601363324149828138580036350963520832164400314484781452683278235932107170559783707966753301898265365138036759165131370611747762236757638506505972137897575010817882252126544235132479921114794198655193795975815358014578918814000766461489363782819436375263235909058721398174413734396743826493492097318434332291234448533001037886125976779757620395338708254351677888757805537461241534157679968551377457711425202142221448741647169250942204695312881099019683064953303531436892353899710499590749131349946754412296029829307283962337024866265385521857657420952785954349893366114137886598196548835627822461726651894610552859184818678508288524825868232369798000275414756123250347157547813693593525061022936307021298660229924732600800526536162333521048621474451362156660840711089839914778761837645775036149502640519184371874307861096898133237208162162321158084962641314630486025880529331749046435811753866619669466654664807026209604914547499008658202187249376515890305785334300514066149439714820945621170421985830659387600589)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183494429748152206079828368220773804757920902283272 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11522
  rw [show get s15 11522 = 32566525367594646634391880183494429748152206079828368220773804757920902283272 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183494429748152206079828368220773804757920902283272)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183494429748152206079828368220773804757920902283272 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183494429748152206079828368220773804757920902283272 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b56,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b56 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
