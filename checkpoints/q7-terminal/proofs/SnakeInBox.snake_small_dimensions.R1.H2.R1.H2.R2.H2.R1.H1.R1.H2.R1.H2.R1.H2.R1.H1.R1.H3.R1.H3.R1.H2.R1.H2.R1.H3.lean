import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 12645390409731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 44535522664463) (leaf 4210959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4309263)) (.fork (leaf 4342031) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 64327134912533) (.fork (leaf 4325653) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 4325655) (leaf 4342039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 35737953378329) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870935) (leaf 52231030431771)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 34637770711055)))) (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4374835) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 30239992635415)) (.fork (leaf 34638307581975) (.fork (leaf 100609542250535) (leaf 100609005248535)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 35738356244535) (leaf 69823350956091)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (.fork (leaf 35738356260921) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))))) (.fork (.fork (.fork (leaf 48933972287557) (leaf 4243781)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4342087) (leaf 57729259987013))) (.fork (.fork (leaf 44535120437257) (leaf 57730333745221)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 53332287299657) (leaf 62129454063689)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))))) (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4391247) (leaf 53331750412361)))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62128917192777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4243795) (leaf 4325715)) (.fork (leaf 51132995510293) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 47834326425623) (.fork (leaf 846815668756404478836625424406) (leaf 53332287348821)))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 53332287348761) (.fork (leaf 48934106505241) (leaf 53332287332425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555767837) (.fork (leaf 861672762837914890463374573596) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4325725) (leaf 4342109)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70925010313305) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 57731273269289) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (leaf 69826572574827)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 70926084186193))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 921101138278652443468940214356)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4325749)) (.fork (leaf 69826975031351) (.fork (leaf 4301323) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 137996964618299) (.fork (leaf 137996964552763) (leaf 4268551)))) (.fork (.fork (leaf 70927023824959) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023743073)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926084087873) (leaf 74225961426947))) (.fork (.fork (leaf 76424984682499) (leaf 76425118900227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 970605443289509502063450554376))))) (.fork (.fork (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4571529)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4456847) (leaf 88520417992841)) (.fork (leaf 88520417992721) (.fork (leaf 88520417976457) (leaf 88520417976337)))) (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 114909770817553) (.fork (leaf 990414902064831194602836918288) (leaf 4424081)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 4473237) (leaf 87421711769627)) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 88521357615255) (leaf 88521357615247))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 4424097) (leaf 4489633)))) (.fork (.fork (leaf 4538785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (.fork (leaf 4506021) (leaf 4555173)))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4571559) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 103915460010029) (leaf 103915459813421)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4571565) (.fork (leaf 131404458746027) (leaf 131404458745903)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (.fork (leaf 4407731) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 135802505322675) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084492905179650891422031331382) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 106115288719541)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 141303955857593)) (.fork (leaf 4473273) (.fork (leaf 105015911276699) (leaf 105015911211163)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895)))) (.fork (.fork (leaf 4555199) (leaf 106115691389089)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827)))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339)))) (.fork (.fork (leaf 121510330277973) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 1163737993836125587323841855574)) (.fork (leaf 136905775325399) (.fork (leaf 136903762043093) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 139103053766869)))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178586625400023222798062420060) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4489693))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 131407277777123) (leaf 131407143526567)))) (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 136905372803301) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4506095)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 141304224751861) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 136905775554793)) (.fork (leaf 136905641238713) (.fork (leaf 141303956185305) (leaf 136904835801273)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4588029) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 117107719839761) (leaf 137998441078801)))) (.fork (.fork (leaf 98418035154991) (leaf 138000722780211)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003138699351))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13691412556)))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976)))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086)))) (.fork (.fork (leaf 13087719478) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516)))) (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩,⟨(jointC h 37 0 59 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071435)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4169867)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2695315)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891923) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 20335231000))))) (.fork (.fork (.fork (leaf 20737884184) (leaf 21543190552)) (.fork (leaf 22080061464) (.fork (leaf 22482714648) (leaf 23690674200)))) (.fork (.fork (leaf 24764416024) (leaf 25703940120)) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 30133125144)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 35 0 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3285027) (leaf 3285155)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3514531) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25704120366) (leaf 26912079918)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 33354530862)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 62 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 31072878644) (leaf 33354580020)))) (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 26912145462) (.fork (leaf 28925411382) (leaf 30133370934)))) (.fork (.fork (leaf 30938677302) (leaf 31072895030)) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18322292800))))) (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184)))) (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 26912227392) (leaf 29462364224)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (leaf 33354678336))) (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3285059)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 23020011596)) (.fork (leaf 23691100236) (.fork (leaf 24764842060) (leaf 25704366156)))) (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 30133551180) (.fork (leaf 33354776652) (leaf 33891647564)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 42 0 (by decide))⟩,⟨(endpointC h 37 0 47 0 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160083020) (leaf 18322407502)) (.fork (leaf 18859278414) (leaf 19933020238))) (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23691165780)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 34160164950) (leaf 18322686064))))) (.fork (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 23691395184) (.fork (leaf 26912620656) (leaf 28925886576)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30939152496) (leaf 33355071600))) (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 18322751608) (.fork (leaf 19933364344) (leaf 20336017528))))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22483501176) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (leaf 26912686200) (leaf 28925952120)) (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20336050300)))) (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 28791767164) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 29462855804) (leaf 30133944444)) (.fork (leaf 30939250812) (.fork (leaf 31476121724) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 21 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 41 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 44535522664463) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4309263)) (.fork (leaf 4342031) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 64327134912533) (.fork (leaf 4325653) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 4325655) (leaf 4342039)))))) (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 35737953378329) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 51129237069845) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870935) (leaf 52231030431771)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 34637770711055)))) (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4374835) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 30239992635415)) (.fork (leaf 34638307581975) (.fork (leaf 100609542250535) (leaf 100609005248535)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 35738356244535) (leaf 69823350956091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (.fork (leaf 35738356260921) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))))) (.fork (.fork (.fork (leaf 48933972287557) (leaf 4243781)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4342087) (leaf 57729259987013))) (.fork (.fork (leaf 44535120437257) (leaf 57730333745221)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 53332287299657) (leaf 62129454063689)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))))) (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4391247) (leaf 53331750412361)))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62128917192777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4243795) (leaf 4325715)) (.fork (leaf 51132995510293) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 47834326425623) (.fork (leaf 846815668756404478836625424406) (leaf 53332287348821)))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 53332287348761) (.fork (leaf 48934106505241) (leaf 53332287332425)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555767837) (.fork (leaf 861672762837914890463374573596) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4325725) (leaf 4342109)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70925010313305) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 57731273269289) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (leaf 69826572574827)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574799) (leaf 69826572574767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 70926084186193))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 921101138278652443468940214356)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4325749)) (.fork (leaf 69826975031351) (.fork (leaf 4301323) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 137996964618299) (.fork (leaf 137996964552763) (leaf 4268551)))) (.fork (.fork (leaf 70927023824959) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023743073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926084087873) (leaf 74225961426947))) (.fork (.fork (leaf 76424984682499) (leaf 76425118900227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))))) (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 970605443289509502063450554376))))) (.fork (.fork (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4571529)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4456847) (leaf 88520417992841)) (.fork (leaf 88520417992721) (.fork (leaf 88520417976457) (leaf 88520417976337)))) (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 114909770817553) (.fork (leaf 990414902064831194602836918288) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 4473237) (leaf 87421711769627)) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 88521357615255) (leaf 88521357615247))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 4424097) (leaf 4489633)))) (.fork (.fork (leaf 4538785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (.fork (leaf 4506021) (leaf 4555173)))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4571559) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 103915460010029) (leaf 103915459813421)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4571565) (.fork (leaf 131404458746027) (leaf 131404458745903)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (.fork (leaf 4407731) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 135802505322675) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084492905179650891422031331382) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 106115288719541)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 141303955857593)) (.fork (leaf 4473273) (.fork (leaf 105015911276699) (leaf 105015911211163)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895)))) (.fork (.fork (leaf 4555199) (leaf 106115691389089)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827)))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339)))) (.fork (.fork (leaf 121510330277973) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 1163737993836125587323841855574)) (.fork (leaf 136905775325399) (.fork (leaf 136903762043093) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (leaf 1168683104938148213610415063128)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 139103053766869)))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1178595087991454503742496538716)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1178586625400023222798062420060) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4489693))) (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 131407277777123) (leaf 131407143526567)))) (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 136905372803301) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4506095)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 141304224751861) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 136905775554793)) (.fork (leaf 136905641238713) (.fork (leaf 141303956185305) (leaf 136904835801273)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4588029) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 117107719839761) (leaf 137998441078801)))) (.fork (.fork (leaf 98418035154991) (leaf 138000722780211)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003138699351))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))))) (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13691412556)))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976)))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086)))) (.fork (.fork (leaf 13087719478) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516)))) (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4169867)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 2695315)))))) (.fork (.fork (.fork (.fork (leaf 2891923) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 20335231000))))) (.fork (.fork (.fork (leaf 20737884184) (leaf 21543190552)) (.fork (leaf 22080061464) (.fork (leaf 22482714648) (leaf 23690674200)))) (.fork (.fork (leaf 24764416024) (leaf 25703940120)) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 30133125144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3285027) (leaf 3285155)))))) (.fork (.fork (.fork (.fork (leaf 3514531) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25704120366) (leaf 26912079918)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 33354530862))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (leaf 18859065396))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 31072878644) (leaf 33354580020)))) (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))))) (.fork (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 26912145462) (.fork (leaf 28925411382) (leaf 30133370934)))) (.fork (.fork (leaf 30938677302) (leaf 31072895030)) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18322292800))))) (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184)))) (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 26912227392) (leaf 29462364224))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (leaf 33354678336))) (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3285059)))))) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 23020011596)) (.fork (leaf 23691100236) (.fork (leaf 24764842060) (leaf 25704366156)))) (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 30133551180) (.fork (leaf 33354776652) (leaf 33891647564)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34160083020) (leaf 18322407502)) (.fork (leaf 18859278414) (leaf 19933020238))) (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23691165780)))))) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 34160164950) (leaf 18322686064))))) (.fork (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 23691395184) (.fork (leaf 26912620656) (leaf 28925886576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30939152496) (leaf 33355071600))) (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 18322751608) (.fork (leaf 19933364344) (leaf 20336017528))))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22483501176) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (leaf 26912686200) (leaf 28925952120)) (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 33355137144)))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20336050300)))) (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 28791767164) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 29462855804) (leaf 30133944444)) (.fork (leaf 30939250812) (.fork (leaf 31476121724) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35421459800942293848065,43893531317140859200334999466348547,244597423605448176702958263867608043537,186104251986539797038821883895200616472,43974660955555465882030788471492633,22717804197570936019325552790081563,43567507215594198805125342282715169,42512821916204311943080085215842338,180786690887057399296261342489443831844,180786690887057399296261375476134842406,4536095224758256227553485590567,32886730854116157514563312765433374896712696565803,329669314529127012267222960764056244268,40161567950068951842328705229721647,22717804196366732980586534314741811,204715716399240931661029344854877540409,180781498580256658232740009300354928699,43567269502090665129625028923592765,186104251986542214742670987781759832127,196739373710084838569004015051107209283,180786691055417244786286724495748370501,3169205089899514502266808700998,334986226631124635566015735788138664007,145237708872,143085244489,110339657803,3644650234838908657026756776012,2439314167801031911181859215795346656301135,337644439194149424428049649083057311826,3644650234838908665822849798227,41216362200273177183272971102195798,337644682622678749505226878858565652569,24989711405599679413259709092335707,147387617372,111951056990,258732558926366215664046175,233350872963422064103657568,149531234401,146314006626,139865002083,29856826167367962444069992996016228,3347527697054309484932488564837,129667797095,3644632100508856551023087980648,142011240553,15578396065443909484708332898619499,310722420152270789985177709,232140323415797669238149231,233962301564917945434128989302559871088,37929982867170267762805,212692057929625910616795628322530791551,233962301564954213651349200758264303744,196739374274607258476056057037340283027,25962752021863400093065534578921622,212692057335377215059369014069516308633,24015492156778941549673108508283035,24015492156778941693797094019338450,200727545010068634460472869235045372115,1644360053834124851057981014944967000494292,196739374185455023761037313553412002010,24016036828635119678110564402598109,20528264717921630841987060077301987,64679164386401550417291852962462542091145583038722,329669314608361220000863099292069925123,517874708467822239119925686599614400055540182372094227,186104252075671479867369263687937560852,43162096766047774152942870219264280,24989711368122979023220606944547098,186104251986539797038821883895201075483,751328401830199965595201289394025873053751355124289875,2852987183987613459930882397916924739916137,124841732303297701175686245927822244450088390662299169327155035978013791844097325628199399,43242750948432238402841872903016937,1022703471210828910430003620127542834694326149731280580802152737509900996331905238834768056831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 208591898740786397758352487759644716551832582429323224802183192507711936537297296223086368996080573422450124179302998772521100674922401465045358456435486349872593396229495049938340964782456827953369708033864973992596567472366761443140861095838992387064404847991946815588767660871873800744878531002075834774665198222495633823462203013726669521092946119587263413220150357335579830241310024604669590673537503859629063880124815685795522793727578961851058009726998032562416585327988517548224170376263243425158843096516521412690583381309656346279187682179500780705871835068907515573182682718237671486902570976773404882964533407930873026317650766612705847965813347911300001559155288215602407736025832398962995101911540074853466155847256130813008119180959385364500775047449127589998621764763870592774060109512140828279182009864787230287613204138416397130766746711356914326505215068203338164926073322639718852916851092806177473894564495383428820655316167092457481173383944432347048374465403231267294154040928261431728031883422480228022268381085008029982453434909269234016326042454074139099560410286189588928910748936762562272173516112544732947521392666676432005085042639800324730236923707052321954198098430794587704248890333207160825176239767547073086141215372343101709735624827952845920327820948432542603565972747722901168183333240269305479319457016314878366077614624224614706256831626771145679926123473586156043705167371043813483060507509473434397845475758704691434382385673484497255401288629855328330512792417072449683443101367991717711170661994652951910950957684870451220521718956736782052008545045209452964934248909307645574882524025619941548702044319777753587130018429906287575480656820133040578725253194252103819340311960024380780109572820762566111808161056038811109984255508987191184288395576874722085398546566285313593823474052764690279378790144484154217818543874002998288463090174774407609153211233809017381843297866040548613062767834040000069974863101847176160657820796266076702885154482078711248339523926766825631180071182154691576612862381936871355168895686155097078293669724593250150143632791194996974769156884539837759372234639399925309157186942655950029642559624907077235489470123798830572844284532990359065332583105432790571907391671551525937180045508657222499169790681091213552676857863352451537647074022530295403909847501731483756360912928715057827516649580703221558715093565525198298283239953566872169493390587455228475210722095747143021568640027713120260604379276704213986906515924463953979942816999517491635844517743051150158197500516316185183189271526338343013409143642172538269078627248650908071324199149579967203130647611028778652749791525733652310841684328262704787956896906622692641537496248789094305853490306609538104494391455429705775911868902569472681516706612585534274053429651274545047683009259077886348127389257481080704684225263591373502575578900579286491287105224538682337257361632470106749309437443877219124185996846666661513305626547332980847000795418681471572680478677325867989272329011998277064981945100830890258140991081680885224687326532683526589251449535374127390950650657545901394791810246240908357052124461234435080809828718150876044876834709311533659501197927658336813390)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [40242836255903469238386607994999316,285803329997958015855437189731939979800,212690516010896621932307325074059301415,20743072342043673864695520838187078320308342552814615781986639336136438940028438289301595548646473092125644096683694736609833,2911758290802637286683556647467,22717804197572706780649241734025773,4912455596463784758257670165039,148459852336,37321971159045143031472553543995954,37731098487516112014219947007652923117061866061660923302462769796513037689053684339808772419581518731834452152884,2341300881777161219535163002771723456516661,34887794776707811614253449079099962,41657524977320113908159717963498964063937754141246,1393962082617527843616429619147690730066503,13484440867724141226532758579488599360697709467153926236431389186752915018907409288991620289073739,4575714140242945341170752361036,4912455596463820795857493037645,6204287331346666654518686071043287980762753540412666548819,152295709699862316163132502434075991745819202450427701948050767412850304874160582994124688488053412436,44542568424457712653901311507501655,914780032049367663205597321200357838721634,41945152189828673927506035142103651,334986226591504507170974256626002563684,20908427126314014056412224559173421836187554078544900056813286154810117121041908098205444202579419731904407228362497240666727,32453915510860388584745727925981807,396614611081560572021719545929895869164121996430412034708018565788,3268289863133308068728265839261,40242687689799242288995239051301536,200727545010068633427437175704557556390,150108458975079304238760000206958370380466033019534489511624996806440351874961207070901175311030358696,305741587804222453912633502745214980780,4476666848432088471460024292014,249061152369449182266397362,93546854880940181901302543854556735544248930931383,291386395854648575399826104,2674044785497858175912212894396,904031575804392245143645056591249485087655456158094014,110356576607101797108096338200095887757124739273409,114018822016171544033578303436786190461220329325715682352124645761594031301194399696911533459439686343,24503042583951422942627205405414088,24502874220481368725427580695941833,24503517952928574582014416839185098,180786690877146625427060612515202601675,149014833612699734823538339070668132306871040220007081334936975464153279288384414468487744291808547533,25962752096817538833002882751959760,42837340469862738669863241236419286,43486615319706200879726026239840984,149835052634493364295178027405837240318878478756592035998596639441557011663084180439696561733192192733,150928677996884870257364278519396051001555063472038642216809524744761988162683868401308318321703719646,45110337178784414483880451213759201,44461359499843887198057040104985315,45110475893359959425771834543510247,45434994447018386152554990564086504,138791064297,138790015722,138790277867,138790802156,138791850733,138791981806,138792112879,41944676733798531495709248820712176,41944914447302065171209562179834609,139865527027,139865985780,139866313461,139867099894,42269195287456958222492404841288439,145237447416,145237840633,145238627066,145238758139,147921208250296292314387497979840749015112863588641277075199226200030398875761831147677662134007304956,147921208250308228861352087957109321624194455504560475116724090160948302788784726506875987703297020669,43893452030941640426186517068976894,146312434432,146312958721,149014833612687798276573749093399559697789448304087883293412111503235375375361519109289418722518831874,44218049870799285927118155486925571,140937827076,140938351365,140939399942,42593713841115384949275560861864711,142011306760,142012093193,142013141770,142014452491,42918232394773811676058716882440972,42918707850803954107855503203832589,143087670030,143085310735,143086883600,143085048593,143084983058,143086818067,143087276820,143087538965,144159052566,144159904535,144158790424,144159576858,144160363291,147385389852,147386438429,147386569502,147385914143,147383948065,147384341282,147385455395,147385520932,148457952037,148461097766,148459655975,148459983657,148459918122,148461032235,151202084337470810200946251320517181063142617734981095729837882109645328374560895032512931899541885740,44867086978116139380684467528078125,44866948263540594438793084198327086,44867007691916920606535985130705711,149531693872,149532218161,149533397810,149533659955,152295709699874252710097092411344564354900794366346899989575631373768208787183478353323014057343128372,150606156597,150607008566,150605435703,150605173560,153389335062253822125318753547634802428495787165874308166263652716055281373760270955736445076564939578,153389335062265758672283343524903375037577379081793506207788516676973185286783166314934770645854655291,41864200768830801872999792976761660,42269848960903835281478738002481981,43567923175537542188611362084787006,44542112777886345611356556604085055,19148456740462739700920832449975104,45110416416619516040888584421905217,44217990394058842542234905365320514,44867027501375695995801217406473027,45516064608692549449367529447625540,167501875925639862725580610421598851909,25963197756440607443559670334100294,972117851174282999701952310399894768157904217258699572752447745668057653226900696162963630454402324173639,37159692081219635016118158491751240,2931508511770125558515583161161,2931578632419250345192301826890,2931520601028285667213412930379,29857420399139886651724736125899596,37322020676646271670718814619046733,32291636424574613711617968346075982,3169281252668908119266956415823,3169281252668872081673844429648,3644650234838872628229737812817,4417277155518394959670354580306,2674044787859293618926168249171,216680227991626147812073671582868935508,4912455596463784758257938600789,29856974740725743914825768683082582,3307908780684068547398021354327,3307908778618033211142551573336,3307908780684086572792720855897,4674732419752592854441660257114,2753282622960706511864854680411,2733473164185317259833700914012,4357848779192263241168394654557,2931567749578026538715247285086,2931509719957967308410813944671,3248480404358026903089242706784,3248480404358026903088705835873,3446574989898129970780940669794,4714380351965818014969986159459,3882421773158038008253802222436,3882421773158038008253802287973,4575694797429831507103957062502,215350837716757361802056450171237143399,3684259481425906158219733635944,4575714142308998702819847902057,4575714142308980677426222142314,4912455596463820795851050586987,4912437462133768681051288769388,4892646137688395506226247963501,4120135278462438790265752261486,4120135278462438794664872776559,280485769175762097949789580204547707760,4120135273887592216790255014769,3882421773158037992859834127218,4714346501600092891192249684851,4120135278462438794663798772596,4437086614293820249297305211765,3169281252668908119269104423798,3644650234838908665829293298551,3644650234838908665829292249976,3307908780684086572791647114105,3307908780684086572792722690938,2931567749577900431328611144571,2931567749578026538715785073532,2931567749578026538715784156029,2931567748397308810611199841150,3248480404358026903089244672895,3248461060364195340917863093120,3248480403177309174984658391937,3248480404357900795702069695362,29856826167367962444069992995918724,24014927634359034497631122274653061,28559851265248772635984480359682950,25962603507745050016945417319617415,3644649025913053013600563106696,24015492156778941549673108507726729,36348613544294680262278551577203594,40242836246231324739633639013782411,2931530272877618485211369182092,24015492193046716318264766279848846,37731171899637729434181243436288538238362822412262289197675543192703007277002984014427576565054949945367364965263,168823957093254055133703095283208956804547094123408,4549711394572603867728902718383357571207631762,26611551472501989533895802172478355,244591987909753951450929009756027917204,35374939035030261663501614721930134,354244615838900883189965544579389297560,2896650335649181557428597256690425469670297,265862476172014914599450145013847561114,34238985495089327314007140776121243,10544766670267242386942714080437423178983288814222006817692,108163253709872121097190598311940256327146248868767,309093158809731991534934989394584442365805439774602415387719229665078283646667644013011474381472134217659754245329825,1227448751181769643788453910392284034628322179399801868802210630689353497634127643496564825662479697253284,1481023850745307100354381416260042961982373,29856974723800339718400574065513383,34887794776707811614198458733532075,305740289611161949215212099532488086445,372203474579307724337596985681841820591,4014558846679475540925042548922244879570113457,14328843262836217477261686473014408418909360513866931843418966393235610721355538633669,3479275619725248328983523385117586881175983047,168165110917787155334188282055131665355,244591987919657472651178308204752180172,1484762178059136712309388905867018780776934723655472078,40242836246231324307301269732037583,163707363415856724000925370810305104239307542402002,212690516020836410021178806148493480915,212690516020761455292052988652118086612,34887626399937359663845067264857047,110356576607101797108096338201424233487612941472728,110356576607101798487359663146507944383646524543961,2880193821469335973430541766318724724397018,37240900967143111301280301044536283,233962301564954213651349218352329397212,1256565432829983310851036195298520476572299198896580381174465833250702594304153078960193197572893388116959,11106778459664890910575025910906120530865951719,119642852593410636267825210153010729964,233962301257902770176704795057203450861,1644360048722650621809050329489009789146096,24015403003335005581428613681812465,1355813235325100650345196425946160530461686,337644682622694467902191211262225814520,37159860451945310204367207345001466,168818069696512337560787297262930307031310377686012,50825521818391893233817076293986644881613221193229484379870206,285803329859305104825625751834766808063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2547980655363596512494946419909926672719638568395852328493944594823947298152671023048516438157954462025438477849886471958490701315109770518691972532300270935586655075514689404083770042002697673150405364622834674368665616197533629635464966650217842851982633882796092407656913743264366746721177859131797950876821022127429538317848861140966230142589603035290381408390381069396815546436115353075190117148701254300788289983631326445499622622484524200207491184025154755431449899847992688172652215810502572041162409720450945072616808449065670101917224678730483345243814932726995485283937078918867204887864811973199802447492780539495883575843311242850559530117635236405692103851502458654180104086369183854523053276138270109696191155240488490523309158422984540576994117473327978342894494134748795821717636764080950503015495792487786215606408516944168996661735589558167037706149898688971277646859514212982435564543165562538542759033786832072868096863276359743828891463014043370733829939279534577002741842335690430107790540012642171893915803627310274232819503821519866757972228555969042219721522447418348035371104446890458622450961623353521354439028656557089613439957013575135464446267237555842907480924456112660791938851616225296028144850147383017456170846831301490303248740945155623593739159945939867656977395085124259524915468292280443842680342835877189137828058432398763208065899443420213136103012843312346812346748675889564343357516824066673820064435003140971019555833984277095627141267384991813505073659356163337543923625447971224027351051686175315933194662695378693453722175389393315327455730460665342531450019085615284654308957862843653667589194178524095865590410237666018933178807253605528380121290003914347823559194893442132088078112737389125963506729109569811559500609027510151948139410029501954077837958049512083502854115859780593403578551829498319817083405084003812822719993970679786605016080701808775840285035522526743915905892331603888747657627839996346211665210414366558652738584493567914333581044376665376931485240187524817447175261825784338589014258006052700866864190070187365575068485395438013135592257063940488966628857082004132475568895509651177508371596308237810866221100744791435053572777720671437422828117807992642597989588170161878280370685016080197220047049437449851035122675499280945570459444726750651065216072804391119330914191820588042584142624287953704620092327707771060693099245640244398528279248002109380985841576549795853361691267517278833797999016459567086024808606124914341869708555232468241620725672978377118372916886415983242341901006844475530683462432753815466956969546801184288290785234777299492903005199069975337829508543619273440493631298480543699676940019915154297686902547936090112484928390273106397393255853677525130854257868946745302364914100459239176621030800995413691982992640026198419286827978496888952566692123585250881096438394353115136451974152154090786998969386469580457108428665745378408219136389197330236762046254538050883910956214159077758870070071528029088900610266440443721417167277251903944959077092418874784366609919253400047832278036609678556758507670409322861644372300137110732651704299726937466077879322131179325918043275364582459718625639007045363005547465577851901841923494563143597746027858983122862010312937858555827153659273682508172802288970002685762843343336911151543138488222659200272665272795964142318201317180466415292218074344711710120182834500409643062034157060659403967291167615473524404611838317185966779407011405166277232917289844032985278873738947639467816879718672616338053290265883344905759172744579630515200785270201447546735658115345683261856063951038491254194431701936010212976342469963545661747490330967582806514992110007527214379399190266110161371513069439763408523354569806277654180362749870614845764714346216684382630195772834002494914859220136815413387118007014259149896652460805132502453664088168555831962767585372046420883653455165986825006141636937300254936502725331031992162143559039868540598230292314925728803055172697387903586901041902512762069527935395820601654487045898597318955648008)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3424156661264719119416813106562478103080212818851044995715855451645846104385524740,233962301564954213651331188558778078213,212690516010896621932289288684243522566,372203474559489802933572223882201469960,24014927625896553688260121381278730,40891843652660117640549271938536460,265862476172013705378482625205320029197,1481023850745019875295676635358312045745166,180786690887019922300633359198328099856,24014927634359181999515117696554002,139584736499511206563735396939718147117142258750485,41216362206313673940457628393935895,68632468332932920620030757111208281590766694789198443846913046277589103283433170885546120513371837465,566724052239329629857441724611896756914042060884162485594038441152066029316925630877002075445710012617755,4575714142308980684023291909149,38182514072554772221589369582627477690671951274168597666123465438517756821652551944588133498394219510536354731039,353595011675925481313622101479824364576,34887794776707664004217072038155316,233962301564954213651421275947709502517,337644682622694467901488632115015619753,2931567749430452586125570872508,24015403004543931401038843735184573,1646049910610857083316987117800318963881777718375852011578602155621665359555151702968668591393,285803329839493228493781202322612229410,124842704015700049481795863354049947217202381666224055074698308652421504462845350156277034,1007336837150244158701753619054280548554028,9024219817992744870435958954572464298066815942094332925236,3248592836820578435619356939573,36348613544294680244259755021210934,337644682622688423272967090107370575159,2901980534962489597410538748409165874566456,36348613544294532688325962169226554,40242836246231619437187652528805180,5392486335268247272759700901990848625470136483550482669009357865751871,36348613611995264138558121526695232,1742442458414731581779862038066639269795142,233962301257902770029004739477326796103,18904711152189870202600669991146826,2931530272730134617810258924877,315253780834788692457506654872031067278124557567106287787317030104238876755270179753912136572379432346459932480083301,70000401236953421667972871593575409357215852825949265018455061983398464351787256941224727722024080745,22480545122202459507281836509948197029135783277,2765985240045063563448456260643141984327022,36348613611995264138558122063566191,180786690877146625427060645501893612912,180786690877146625427060665297129739633,68632468296259807115391376156033066358049026721560185993485535645947417509652588739915727408770159991,4912455596463820727671933408634,2931567750906282192812317611388,980124884216683801100593627296251807044989,11419337390107384065400202550384531895783003520,3248480403915305045320213468546,1742442458415276285070030045950112242636167,348928272010818129802198241841128773001,88431287059663199561875624992787363496949429114250,311559843047478133424519837523847330453147852783052709312529397716089382359612192087555172010057800743399690994816438,311559842753883433640984593292037062718209571844848726194500720141329620026084832863649359871023946480567804288407008,171199958048452990240114523513251615150485707976310776182011023632539688798067041296638041049313143188871327291358633308226580205805546771948,257349264848435297397498206474219362587585204316945807178535255147267464458566637645088367918658627167341363646650558356356343096026943181671120697162111280082512409290496951817727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 51382754994044069601032911652089853400787740926866899261669127845254729752171276508233269887789692334822311599582541257496350926784539345521431900231069511150772216597452914051514656803917033770317532886109978172487451930706151883371558953779014111439152174423564376035715277653736800029733711902230236761718345708073176503892582025460575272919301053319434251776203477067293681582182379213675799315112557762497137143143186914961454281616547581808053205788566907071972564996875988729174828467890167186596527465990335738855987423412776142860069767811400479880089645428355276997371930330254609711333939109515836031564450057410892292245167768338463663553735798059116785280730268923133460787525489558778710455675013444667104729900690617728343101545625693703053574817606376647701328884587751475042443510418669637126084701920525767769790268413396755245775546502919103804252310980714716279938106624652634745038792015863068896618280307264408978543295557842902415006877419177388864981799379619053053314191586225750163428543378472171845661239470619919733036438832401487553588994276069571920011971421300994733463259362686559055152416316541009120758892971885010060384639314130741724653137389848508604025902987488954591821590751125475636733380731676938977989605095170755183237967337458110828999376378315990528646928610067811077780688842172419510686428973437882957510074234164578303604293254425872902495555067508897733016164594781666810360016151070398830005509107284806263480209578431724289409910226249901086335137347194635685954226668460433688144324871833845400192758368024986853264177448875835536815932171312033490305453116135659801614423406705771609478647520528223267579612832016932281420192753253767031075066413401006684512121706632386985620658115378499191776982704006002691259262118415780885299004511206522487707053341087615141207552913354977622990817357695601727929858393147369555352339131315946230848483083750313123079030168868050376534324171414519001548890445701884631085600421183795307993218420367912265994306535175016894904740550785644752420143475616187684174795411280385293754422904082175460716350019420133185428995016815487120358477219836946899311061553959189254701673113726988361404453315931705594163231555834666232518977464972562364189745131635397330122670459838861894464564200855796542830483867568594100562594787542330059580402610622681833695355712646517210997250906959400924990331790944887763775306881084562187231696607610512064312323152023209048839298227022447507290719295118858318065523782709102378138015378389739567808310089288940611711789251382823021481934111612489279923254841188057994258511479692096537900797220648165920945612840449437030409068914837529489566590448497251970205541950564110154869345397323398917782602671876830610340148661631118950034674250933763657456545107940573413279919969852985949998468746612034492009189755672074284567870051079484159473455184745342634418723135792973979259838659962454648335518331886028928735020828753661845886862308722213227167033528197844267698822)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962128096456822748526503732975128,110356576607101798487359663146360226311469650941542,341258444614200919313745958197302217302307576102360681,7963589436819726333558393326795939751326161864213342074810042242787919789092145454726753319461768632822470250,40242836246231324307301269463537332,181245383063859461951829717348181540571412602197742,200732819238771281090624943554426345359,40242806545342526317200218160273301,40242806545342526317202417183528855,1034939117892725394407149770514286756114308590540484061013302366072129330327808026226706192317,27098557110553226165562958680627134,11330096293040006539402480719477573655202961343,3248480404358008888690196355009,88431287059663199562113333663126607758584455468994,5476929649892202222477537253315,309093158809761108489822759306402336877919243164584221289788565738839578746008443310354854910869703492195708301809605,44867176101329992963947236874852294,99064256455,196739779833637423912041247776539154377,5358087406120805716087221327818,19148842992262549350840910433327051,2814859607507293618933214021940750292457420,446096283949101959950211023,36429713539850698912568583945590738,311059148814575586827084950650304993236,26611551472501694385977413647636438,8438462950027488275032746026440664,1030085803425866628615685380059,11683460271360928952060639893886942,24015403025094932410672598896252896,1101589333251067489066889520813367703064002036593367009,52093929536524157818853,147926214579926594366547653569725312544432288999347857422613267544673530387687514496097336586568013798,19148843016445345784024781799430121,86177519594,37321971153000070040366024809945068,1400916559340949263020880701721657102993421545244989421,354245183993966258135752028319805183983,29856974723800044570495402229897200,218001829662727834747198721987784579057,26449272401930184010181749831210994,28559851264039846780347651235780596,233962301555014424824607943530302183416,289791500574969112473386972039515609081,446104400660633770826766330,289791500535351403996074101564446775292,605616390215198918333287783544691008207666079216073264967030151167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 40762169550584338584373505016360266451360093509954614282858506639430009180471692922470164459060926401532547072498718995531895642594948337647192060427622495204443869206149329283173227032345872578193958745313978095219433688934026928866487170872495941564563148247709780249441284287892136796503919003030610695339728221725463261165775678804261957396253914188558319032035699182247294669401114478024532638174602067517940789211206341273002836957661673092919467981093667555787876162418449793151449911706891698876534961437692224171516040776438990891353303826203101897066962793486319090047621809399873440551962690226882260726368110162285365385401335747103312656492178562546388650831238244045080354562982975672716819944484283578422185403188338413625757059354851189503295164398622461604139220613253826451534809349578097829986026005097291661445829096379320382698717442708717451178945262071695423620262486830412752712625315173395033212065842948570114989583612709116779054205982769905971287568052460385570819499325751646057651587868348483143426010143455525390441463504266631057381819393522201779718679106675243425743177349492167945082178731795044414314089694540321774406924833759329303189746796315521758133168717637206140473518602976318693814727982035925090957990527613503841252310699130940085315948556982367656229271737201940994389721996053480925488615767414922078488302464862078527399393191291460926992556890898340742488745087979810057326422776948296082269071573395281602010439028969841815923502916410045332255443413293944968643993116362847147683463728355401883176856198011650358739728072573763739817874676764438725364836572759412445317931487301097325612519820134551178958697833922935442333739469193706505814075659819512650635116347868460644774723591383413924075626695596869549889343710577150494651850577622993928813198752327272264848105242379208135826357587087086390642731900306179795137268029759916437017271388659476366574202465088833374306663174721729130603717741896118129579742676727946796582202845811895526712044412257987446683702436457241860025636500815127857892874658065310949255419777890987792320388673038209331693225962730869616794158676993006514018518636062568181892977222623154651115900152271428170506239614661168125337187643875961174760598488708911823295902426031520678334698083727164320965701332084848009166487653476260745822253396843521376557605572114674479976384206630588321792187257484442922455983989510870911532860616356249157787125466323494756006189005123224290798159617977143564918777015674970421282760233519782468801277771471227401638232749408506449134148169266877183556067600279400882829016558680688671254337022648296145907566829789079282450900183907440948363002240682255737758688236986170252498871169019211239642457770210037529265310930530159177408021000875414391073079887833186268970027374296169698539238907669187746627337216616465738659068495119917611066550813601687676920716463386132742611585613432959399370922397475697069220677778065599609001732487053824284196822150331899715236)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [9024387452232821558911250618473614195940164889310489745409,79197345794,29856974740725743914823576639248388,7258713083013303670230472422430194903333420135508447860743,180791640716103037802978328794078910473,26611551483382321910427464744835082,34238985495088146722386423364818955,40242836255903469112283620210808847,269408099157023010857464874322448136472502234062624785,2765985240045132897769147393483157471631378,3836087548218650282393803440915119821295818772,285803329829580036330057194135986018326,334986226591504509679803576414528870425,334986226631124635565997741180838483996,186104251986539796595883853344057595934,200727545634048443732645679314963470371,25962752096817538850997489246410800,42090544034732784271695180545245267079366615177760806429695794054836999033222008902362166624500038017310852749363,24015403000916416018380011912566836,3169205089899388377286107469878,31804799165710647363615147497199672,10794834846150292915268020629002363708123715641,8478221253777206430983370920053037106088415973707645427820972982863002330798941220142301562640442,2901971893925831704530549098773975979366459,2955855452891219284331082890535930018082295364408603122251720129782755768924660224190922840005398794131137721698402557636311347468351,354244615769565360657607717522465986625,42090544034732784271695180545245267079366615177760806429695794055202374442554734631913087832679144801021854849090,24016086405474498940258565040117828,372203474579310141894088338353777875014,42090544034732784271695180545245267079366615177760806429695794055202374442560716157894113908740208067901841840199,4437078158896686718790319642700,24016086481643909323871688017057878,1287202962679106736687261877917840783126101621098420311,24014927634359181999515119844038745,305742967166545125882749791263095396443,25962752021862366931282223063636062,5138005863614841830040915593902010141524245016816504691124974860254196098945399921617933826714480484829730914,1377018814961397298710094143134070100016189727008233571,24014917718748576448615305640974436,3644650234838872628229469378662,196739779833647096794409754901029820520,24014927625896258540359344638302314,92410168387665774227149247423595609099160528835196874580695148,24015095995414188626730668753361005,353584951561122601090581810463697344623,25963197680277837977869680838187121,186104251956814728986137381747525163122,40242836246231619959664587495086195,42090544034732784271695180545245267079366615177760806429695794055202374442554070017915195374742656868694695712886,305741506674584039602324779197553580152,1408687486448271667643173461590770858645081367477715116475356081433047568114820332386127817012501979198735423893509040410718798157946,42090544034732784271695180545245267079366615177760806429695794055202374442547423553328579408755895834350280874109,29856974740725743986867969826723966,350936555684355638941192705867319154816,25962742176372263093350481607530625,27098557110553226165562959485933698,29856974740725743986942745207380099,36348613611995264102518327780743300,24015403004542750683297541253535878,337644682622688419878622027969315346567,24014927634359919941346655232825481,354245183993957794326849152608494524555,180789044280397931634582743388680099981,24502874167286566609022247913330831,85508105368150102447628187303475393256966192437393,289791906767859638938543304787067803795,24014897915335315691232747059419285,40242836246230733993472114470328470,24014917721167018437698118224189591,25962742176372263093370273354127512,212690516020836410021178788556307437721,22124680539817591831485038769703506774580435098,36348583891762914624417102766184606,37321971167507476194809173950994592,1611636444846032052761212015524481206032546,1227448751181769643788453969677833724134214236268146193250419451563585646442096431698847837714002072901796,11280538133259982205459231384879482356524236259778277808293,3307908780684068547398826662055,334986226631124637632033121417578682537,351586159847331051444157930458828609707,7185365533183142765304689907545254166848279199368771735622302692382894,353583896776796470836774495817057769648,13312135857841053437673007692034036522292676512016852914938358214938302132867699583024190577499950165491134045399932349655431009024766905078627014840,311559842919022054320755966877525167618240722193038184606633647603055160259451887905303630513357784904267238950377659,2417957532231781222505638186630547798858516449656655841630290684977711368964477038392417942955737217318454714108642886578216594675902,305742966938749651101484358611524524225,354245183993957793293813470082250152133,362235400544715411550911641877412190406,180786691055417244786286724494137727175,42090544034732784271695180545245267079366615177760806429695794050817735633526719812483413634702275550338542049480,359053624936848659371366603,41468604950067456088272,25962128092829455029901055595911378,233962301564917944991317048532981881044,233962301257901561250849151631009781974,2703702151933648721566110947543,4912455596463262281318677256408,24015403004542750683273349849848025,2703962104782417766923493152987,48253119771931322661836075887608887109709696723477544380813923357854872723802637478486801857980494440289034934496,674797388320658709017167376186232888726877502139039446054271179228204613813537001279493044309201802910417570922830054,25962752021862366931282220647487720,24014917728420573355390289171454187,233962301555033768375573541551139199212,29856964820279139865504664390113517,29856964820280025435358374872520942,627197981398296121831166454333741472354033815529358482803341657729539993622222000379363400255628000729360,196739779833645886687998519554443843976,244591987909753951450929009756027132302,344805736732530968753726919026649227914171311536216526272067944900221139945989415278297871275702681131101311830432146,42090544034732784271695180545245267079366615177760806429695794054837400462980435315163174406530729187846333241747,2931567749135250637747737106836,24015492194255199235868844431808917,5138005863614841830040915593902010141524245016816504691124974860120391627753242627107744974894104583264639394,50420795537760240583933062988198447442835237318388345641179608,4660955911744899104873550436215833363064343043274315833416495120699005382222772851956961573691971910410279417,568964344695422254510207811143162529511972034432741154910604828005205630315684227685010490880185314941439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 25169575987611485095983315977630681328495761494982356599386691815821247701617049898530903939580758927886432232947185817474165319271694306466918923753991902396946199870662501004303276705184020522148588480899124762529107382722440735094471148681052170141880378014379233902305579052525523706558534499571603537421666211360265402936811480324784973840826166381527037641241143044217197402780033563666528162804153503134533516783488232713096944688674503017240085732601544138475101647686071662998324137883427545973085720615803499540103535857557052653852980239278637678239116323487476744295099215986467969164735148989012702225877038693718592003516027203696914321881830035596544907771639935692866918805544917257253274162365722342523869095372548780352941556978121719367916135687577808472869047051782895494199350991276471310185682608626943351793585023740999559982006168829107676066045801230865679259882525383129916463723120786445315894812700393006998696026277266310197921867139909360092530575714481316914954204778126440525537127244280481011197371826698302147404352142854856140387986854457147419937043906038668821719585752080922016658966176361467951458340963776316923125570619393927482000965306931981247301353242888195697581719723078742199641242771261327029730257765727560684090554680773759220439595268771731388278551131991224792487599920623151055461001769897825837837996938203509105670436428808993428821216900683589335494834873177971905860393637287684646515212033449018760218385416692047981611218242596828274791467789556226227570544818688801989509987586026537647933150090489532871265857378173116443334546318993007583911646789650915321092837221720961730669874336669646632741149276241858466917341257783881476693200834487831361209189842018381832981017633912862344832190200748346040216360311593405689501333157815964016523161172350270114970176945043159701245072670762194101567587461622642694560920754498229408957804765828956343570787577346631992443636949866991910588170464624754519690229894191804313098564269174495637864180771740256565721152492830278401437950772020026580496712387257666695827610590115262536044555170689497254167867507579870316371829036792770497939534280061722432000342729651484414866359021157340892042277650578800838783053377258288182903241062671952862315868581486453594475118666086879952471088890559637100077478809989524573891446478868673152776945876784699306912870944995416480892495942907407841240441469216186105982395669406112877972121700021546081298646131118337106090464011272432812506419457676268406731408768153409799370470063531130532938767249284043127780970663709996221288982109244743907765254152808905664708813980972578749874895841852870872195301652578527440690272415973198393021352428405126401925891233583343722946018052252059256379802470871729658576093084475900395520979593304990310441559466100204004281864924235013997644470882022545546371766181090725550227039896697554120328437586753596789538476153509215183398229836437340372949704017943609739637925851012229664479134509200690441099404219523649432984078871720353448369048326027334330665185094007213336696294944032311512284644705974446926011610921739893059649388933950313914029920093907406735572485973047864537409187823010495679062603029902096768762668586165565941312607536163174521682463586649826727116992678297201549224)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [204715715834672573900997489475398572545,29857420400348812579478538015906306,6154882267792998118155891478051568291361669257871873088003,1000039293662563061877104195975394580654031693415927674912939095702217152796602354900529571007941076685685217787960648722975291681193173400525332,22068687851210498055109441380162070,22124680549787531966617639276617321827729316376,334986226591490000061138881075369220633,233962301564954213651187057966533351962,2824648595312893696030530920666310475072891384104685783220780604745220204461388746173692425331899308109029416857118022171,180786690887019922300471196623978011164,2986071227274720587758410269547509128921636494270325903236722953330368492767854789101010039589631970352979309165606443551,163011393024902075038531793293610792933237941109489202074516950982885866726231899870354715529746188769500755764268936630257391770042064017955,24015403025095965428340726094666277,180786691055409991231495137509729638950,2901971893276794588750624522022908462209575,180786690877146625427060645504041392682,233962301564954213651349202946281675308,13732644744760477662857886165045544297675492750495447063086,40242836246230734389795478748699183,24015403025095670316473141196266033,24014927624687332720740317417151027,110356576607101798486824804139141376371162039458358,116933333969600480352173641170382078465030152788537,29856974723800044570442618959862330,204715715834702797636819731746839632443,25962603507745050016945417319389756,957909102869360940312429130533429382574964507863980607,119857585710319015125355296985217002404918193134144,1595459957349382108992000183049648198050710214917855809,14274088619335996136739944808491782799710493252,4912451970867007538901256018504,4912447133983083493446827645514,34888101777375073651259213396515403,289792231296310772607553017854593473100,24015403025097441221909818387503694,354244615838900884223001227105633671782,9024387452232821558911250618473614195940038788520923372135,285803573386873259675482277098955414158,25962762000337853134059480454011565,35537218121317955232211248051067567,351586728002387962581041538487933835953,1034939117892725422451871598860167356941931871881613375513640641833085420700622305931405925042,133425568435,108524213413721979672592350405842613943800015461052,150928677996884870682419448567859368677907781352715102153587049606119850169468093200577976253219936984,218001829662727834746766376423557012199,679723090052084374308635022098666144495451640209582898478862008521411415457767286244185185693988304436379169791220487,850780496270947030184693008998123726528879874283497432058440030987,5476922395451732719579233917708,44218158821613624406017164292528909,2989201167175623515244817310355978806434574,359057019408000589192338197,679751948943341500538537905013797487215844434522128234382119014347376573781125288963930857162788709640580983872363290,5568527972357404538431314516008794882966544829615565044241027224571453620957374563272710617421949517256214946687161047855,1236407730150480860630683679514557811740808761388740466941810587093208665118848287278088335635566125718328,5449921675389491555629935521776776791019959851245060828163673063568737536926653107933734953005596173557406548,44645758364790714823638935434552065765151357790973058449025326632229417861878764653480432164166243348102774889315,186104251986504738041974677508349729636,233962301564954213651421278147269630828,44645758369276766894803676302491838680960154654316110441956713935516764158900161181987957641604997419091959585753,5449921675389491555619987235663093965472577855343390923953286942410817610092622638364310566914824627453795295,42090544034732784271695180545245267079366615177760806429695794054106248214555893478339164029386402734462080228321,36672854822355668758200520307481570,23059329904700641910780984190823566856069159907,82978633716053198105260244994960059563799822073972144047586658497545401746016132096281162427873376066060784573413,346274602856122754465285997056611228646,108524213413743915910251451455929092622483256876023,175077693469745842903908886971004904416616448122992941786146251756567485368337294818548735]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2221124727424698255429253898062374020436009795481668667251563743766721463317026081318198176664729758862046620965270728036858150231217211301997948508852046603513146090567230934072795485264386685380718856533006748790223582304066013006381241904426334668850859322426523545181601109093569607954250931504022816476366848584550214794867453473472500394730121953004480118563914187559581922200771303693356816409145886094080299047207360677857695696840393095983837549223956170643688729754324287323859530315053284704988669377738419981679979543316893343787116634816639497985402037493971575856408649635623307960163008642767902105942830352370813286294597819292776633307043305613184961312131119645869058743891031396518019698880979207697925080552622090596999204684476814643773640956404929031635631056543521094729464686454742564221811806881255159036957360148938129215920624403368334262166469214515636289502075650232030195683030162171781259227745876214788532868324564280020208658385103982951479476677977984943890085172157094415976031718501051020294307589271283082884961654286679099342458328815206671393523037192746962870879620070323105686665376704575913754454276263384993613043354638709801098936835708764868809574590622914935730264500658301408399746388628058461939046690982186989091120944444907878728692065786968201840883244420135554623752200917151142098117198404657155643317864978554605341724056640991473016553663873620828527224017883155328405282887396483676065809640072201136360074736937510660826035255784684572001694891751521700661751613783409558727849636363655181930639474153934213503851242748908831571888424398512392064274043527579921047662533479552050318249526806728398351397244741768367465322394659368810388091758802752972169068459513503802834062856814356349457172371680501798827335841939994099432748760122234574536119366208405349401962830461504876117733953886723625602597131227085031767843178446241871302911668776632032538197876073300615653628750254811918358010294027563947619801732716073948006276595022377444809718687228454760757086893709118902533139247737411346480107760980279324488309132625548300946198463491765586593904632543967656434974855023086549311634110726928475324168710745346981817563950848924207772077933726625419032542177003961563732818469763539151158186276968484891812793728661714637063095769019915521100960497399348565271930772668525773823651665704084377240893744179759443362252183759584294726836068394025932403767570462966702789682577980020577423087726013260049064324491867230913618682710437377637164880421857649944842745562380659442594085026879991679920821271795128548208210512590928083006263615281857626900376587690066933116265537205330033316204891734477189288167655003583229072364967046396431751684822811021451851616861051813946869814407267773587183985632938315845357727822524359675266873036010805037310963579170420825793279005576930411532491942158035289025073317713408759858180407928456119086201172357343449921768660551540863440357189003438242880793926976795530598850531397118700706574910547934312880551580462932978444929664412171027440941196667807717)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [200727544534682733232712518555480071198,359086538053597608091556998,69145754588289803814379571264097858696756056809355048633589541681526322065423560238582978456401861428067273120934,877146333777121417525396601715293208506673229153810952042366377290,665273642082166178446395099418769211227122733097058897637719461482072557281450253814719798489507315162487,367552069099320913967103495404497476985,44867631694705819732042758803791227,4536115777825355249546074103164,54455112777958980427133,27422946905149826026989546490666366,37159692092101738334143883918810495,1426203646406363384273394834816,21905774902143333542426947486850433,21905774882800077508576728058011010,23853123972658047252902510973787523,203386325559850936588295129537867521412,36672854840491326993900825301065093,4437086614293694133112160034183,24016086405474351366305971874012554,3169281252668745956693143199116,2931508511770089520916028693901,36672854840491326993900826643242382,5159836853209985630387390553487,42090544034732784271695180545245267079366615177760806429695794055202374442554734631913087832679144805422585716112,42090544034732784271695180545245267079366615177760806429695794055202374442554734631913087832679108772224835886481,42090544034732784271695180545245267079366615177760806429695794050817735633526719812483413634259517663772493847954,42090544034732784271695180545245267079366615177760806429695794055202374442552740789919410458869789090431434333587,5110298694438806177156432043412,5159816296010221388152397012374,5318272621038750063339484913047,22068687852418981315028874801880472,28559851227771334232054041976774041,40891843652658051298917663467380122,3248480405686318590380841639323,305742966998171982208312261200453180828,29856974740725743968868964479966621,2931508511032147689380639907230,28559851264042208053658877703495071,24015403025097441167866622859058592,13247584645229733836846057142770467518093041057,42090544034732784271695180545245267079366615177760806429695794054106248214556558092337056487322854637992220401058,35374988619123491063346348387081635,42090544034732784271695180545245267079366615177760806429695794054106248214556558092337056487322854637992220401060,22068687872975737888951016173575589,1742442458415038590910637794005344580050342,37731098487519666563699067298144816513417876362864284825266520712126826733553423488367118568783412928764208291239,1377018814961397311337922372282001047773227418799971752,1377018815095212671564847581162046185396555404418620842,364510647860683665497852816106873672964066954866983142484951532388960997652326024060181889598343746380963523460177323,82372728066486658815572189475858506923762817120512779921691096019483037884448102892503553455941668533602980797868,14274088619335996136739946431877354068587584941,10128663332046335552761480541507395274869377015206890195038686526985503619628152248044859466962089590252969390,134471354156624449348985499728125682831998405090735,41657524977319448158416254658033963592196535983536,116932263533857536659232071598319016421005533420977,1676260544721728074391595157167801099542558120644517299,43829788191502278696372,330041766593454182076882357,26773830569670458128924066040618422,43893452080509369971880380652953015,44867007741484650152229848714681784,44867176101329992963947234995576249,45110337235605698947248891143232954,44866948320361878902161524127800763,10794834846150292915268020629002363706244439484,6669938462343471475432667843990904493600036108279608352189,360820050377071305521040842085456277883866516007575384031409380258785661010483683295746517513041797594725964028096918107495439806,1624998720239495100386115360142971819597842845023661157262672666735789718400670190702095005118853448139593638176275603550964590600264050660187583,69145754588289803814379577232340775574676558571187472816239159803018614679328884426062283805046784401200210091456,135576198593,2996126126280006132051963374897046369180919818501094447573105059324351180507705357195144251018605231330339288415759080904,212690516010896621932307325074059075029,665273642082166178446395099411532205649790470883085711074676467241243183239847718562253699489012744560093,108524213413721982187621044777635611778373124201957,13247954915654996133583310063550663203737411056,5449921675937105333832868654290332647977850577227320572973567584245453687299217783081669546076625616221871604,2766012489462455210824415181690031185731061,1053717844979177208324426795761812552790788022872186358,2996126126279602469562369303182135482352598409409751407119691577517894949186320244388082275445985261772590280759778057727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 284268151710405389629946395373434031308282902919956324222018902041256063343110823013014207936562100774523944435856860601144763092803399750009264415429114681797579159577586567202812086239430228552443131989318519253901988257786347501101496915544781994177833056075304752732125609091917438515226964695694570088885374301597412575705282393522926583069566663872196331289728589329639111493424127027645388041372466983002686112566233461314749000055981213905536542257851553556564861699217670124099978159302510233821251680144617040744366205759750909087227176313255142173683356416797741705536398280015526407036217611122364755371171652757229753604520989070590590544718975245491771278309294145766243598786548690094458093179488461668414645552424027939686451962210096424404764487962511390627123697931807653562110558527908785646080821660109700455101231872680051184968566353078430151143080389857581925348334156973418624976199212449242029788396946483321297683269737776858793344740503584267315392838676280722022400969883079736906493994577541124736650235722781839544726277963284896722998137927350368095678539036280393092919439547229984407970048653644675320529189865603150335973031476024408119626983474298423258451319057589158254078341205872798158534384499610272882689276055693101414712320268047705163829636240300254927970419168033773823993754167136068082102827807763355228899427856812504862715879980138846724786224766143727367677147023365579112313154192936433295448353298833509467972487208197483425618928790728373863704328052063756006059869186254895326976135933546383520576996048836497793733344886889891376888734984327954776428750049632482275412712230854578690248779077445200017184079808103915328591222843686932956997933986467723876631979374725097586742860139774089318718655656033759583161195550147884961821600088515580646381950414091979087199371154957941802216516767441693386592848098678578072106155064068412387158854159843104407554006104276244701025325046213323386453870936056825144461482956424965011755438173881172769221267924244365401344229791102956048168081871772592669407066254837024256960151850800903502974229296877608789686793382103305719977047761835926060399773944082445377064449738931390985659824531392958280585847463132944583288414750221248983007498208542595462789342599826007084360703635055295339600148058766909250143180630797720346175999260485008896143142820567264074661240882151547303844353758302947019290345999170463277291906960974101469971322522086592753724162532871139987049636112066269644274633950254233762220974260734173210616650482928026690037286880841013365065926784734710348350917243147170216158965436984730304296824813756835866988125660291237896719256683295912033539567896137680854707704484471532036746571906318869356079941529425134625004635456727948198967754036525020586725598736173495755436568580358517952198297062239544982517000856834824385347632002273360182837780633558525664607328902672135643607331497867587553053799812785959908830744495889389744670687150144027389507125142586560119586270469355478161601410400766669969940554247427309547094816087846231215277307149705498485911054243738017377444951139844440604019773)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25962752096817538832985289760185869,889048991724709349664006518457084469592475979370536496,365738052561115274401864581272517843967181296397905937770563548337325402049704464369738247162046860885705074432646890,5449921675937105333832868654290332647977850577227320572973567584869885455850954223995726628328038640405028695,2996126126580656327903902438705747260500971013890341652531028918862106556045208855505110000927696353890566818719900737439,24544265228948736638188768777877526388731113187860785544318186923592968451291945648452378417598349353798332494493712186974207]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 348197887579851912734379672117855098518483800423276657648615169699772307392388749782345815662108352434409858334476007521717526135821325073057404502027423953378149386638300982947927181350300797328676119057556743274886401728668876967411051850133225068495867777653695997270261460373642347435569255670768988825534333196953619765282416080899459706773294054734052971225389011107326266702088185447449309222078796572767249909826257170991430452768415952519335210729941298656464895053610630019214157395593385531098154008010225692544910264475846464272807623877513971982792085234275735170120165008133914642867400450270708218548117385084884360493859762703750132437199872818041381880838909254521324037795704384502493283902122491209064151463798171391112573549032895061823496570933610242801294807012278269017640479443578551132550315786242278555719388017439568574222971886279709113246488465619489567294739496398757712854135400366437821988107895096980007143624883825670769565001294737401510316587010207528228353202715197928148046645028463753242550959659413605711689649848060809601333622073843813278364975146059537685928389647101418904565296904664947361533942619275664620571975842927188896067783255067214158643649941295049677243288873633698881973795552575789742991234825740933062320073418760341655615939245953690105012949835998247249659448159272855466966199831688203334366090128877068141160555129752569164676657641654471736780202161709540703321987716999659475593405178868204218445818371874916005805391050969994346051572220524249087591317033347509047447753331618475152287494197216924769657891870162615897375917793874205017213701327685424309484772303162408056626044928679338944171688998028468873474475202280062208197827265997880882562574939856939109296805174544998626941973624849097917367871743991966638674806349131805703617712997823724626427527284172661463128889487221876473593664635637146873840467441502776550745016618641984449288758820684978098502274873522804048897586956386307129378655382237615130831572203447891860110833508750782575466559019128240621936496647361840628695736268804450832426931721873648264146567376136203735098515350400930795169494524865263994768749279340195596667446217061347756225567963491822393986844596155958315910728246486741476999402349373518455763144075475880841557248297695600983010612878015870694800110945171117957464543129579048056958074738143260567609389189127029823860156200205671458261774993941823414010516250750587165480309342106348785337710186537414531716241350689819566571611231061787691630907074877484940276161265211331495979885670665883628732649084217388224369888012059962027296356468786947839067108065309034297886043205320935375008184075128629201474034161634677733005956673789232648709941913481968356837516605086810537708034625843653333507829)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [665273642082166178446395099400675372067608713040444405880562449248712608312892783696487960414072267186182,3169280043742926342063968493576,24989711405600417246976269611573259,81210161386983176079882214282309005379346766728569873764717095855555738319444919884825179482700750860,388070205934956382462779407,27098557094836157474879251874783249,27098557094836009810795287969996818,26611551472500956498200064340238355,5279133646005376947520297607263,69453655358316969541393652000351484806995843848643404418833087251829071635646528986344417283287392352,2824648595312893696030530920666310475072891384104685783220780604622584638942436941037550562024998946403141155694628151393,244591987919674398055284646012853330097,25962752021863399894898354881601718,180786691213895330479694563797010489535,126048801236874839348396424208572984236974839658955662551594066058043263072956564892144949284332216523,2703749302401941072917420941518,76360514105272758267020817682215853134344916784631877890458367610921515070634004543831841145137552416394493141199,69453588510942877268459186525991067668827602587252007570422297764005257819181036718489605746263695568,22554891247295436036881984493035729,5568527966194810448762444442773268548069611409050743095125079809596163998773042929249310651966635923319011402605134422226,1032591506326227721619506880571793447159745944835580434172847985237057751475453196310225468048628500734170,9991675835614252638611677436961386096025936095,244591987919657472651088220817162936545,8478221253777206430983370920053060145964531699520129544353194919643004500404572875433756290293986,212690516020814649356227553649929003237,291121134763639718960558638954847084775,40242806545342526425350395924062675,212690516020814654078954333288272798180,69453588510942877511218691117095319168686845102719922154283746912198176270768551777596902804692247030,1032591779732478683942063507116629886694053296636013665339196526174315139663503803523263727233881583231480,2750800418449052727052188928657752891550557713492316291370300125781330357613610521740944669287083115363669020973841849709936620184063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 530666994947756427555342479876094377400938584348436524977130375189383884095261956756848302454183370257535112730174657594606905304338952280136649282596968240424081498077952265751397908093843737738350140600340994718491243949301245372708657359574327702926190264673880078387356922947909465640084739850226148977547139841470352262244726887397435649785150273550102878765889431621802701368228987985780155665542102768026057753685896133214422335065569505822997051718393095536128689951404744688083366310613958975474876985381447557603978107006861014163241409939098346905479530491735471529620825735794193112587121630756736249803718113348849467294260190539903510525228339232334807301713916114094010021458500711557407139256896070646374280205894202911324290508928692644733790676011923234214057014693444646044865852921476721831346603611203895723115066957613618190922546830630469660838406637060908192537377025677601009151297970094486628398852761037634914326448826385546300372934723694531558630420063769010333928924987562252964372617123176191339695376626060180986394966064546338191313818563704158079569709660842919930725805714458943137194730006761160252088060838674181422653045884090728350732416014681878757529204996929440726686663940324018695178671994608636499188554947333716761746851481990616174500962411370558559161852319855255261231201567901945643306141833295093767778967034092643216609803936150397906094778396350027072438246011696636747844303368493639714079803696776867835555388864710850580038376756382108997992342368354774722104421754136668820394807619367729153397801710970748517740161735775787891667775391910079167121944257303998621023679530805520386145133726664789951998439230614887180866631536428875701358501475357168177413259919354186244500439727255298491653876784973417351111517674968007926231871525788408717681439158019449411526652256732300566882728539770944318901611487283061372912654206695115039029263975048340902185335604693432588835936343909154084486850541099448137838108517334653223797857569253632061103177521079287048561195367611491434166118760519519319195455309806946775133702560048871344318464152909850270469516692195737623457922215935102718853984976377022654814710217576582457765230522479361563626771759559520325359248819449003912027259049501609160763831086670914445783981012601398314849621626483478258876935210720286418364613761702191396681097133241217839222499899116615831120411796526783540137471757780302785515054607757177424887440930617037836572504174002064557391121530136878238237023167428107835496125574939238493123546175092420229471002006478951691196565647648332536901604598150227902222110126017195151597458223735077468745238177696198501215622573396417410353736199990185131450553895872027861690708359208702800665859690113143120657934015441616686089211153334778117528831955970724262000257161665159792854289300684741151012111459627358225640358903880077455765780867743356)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [204720989895025047185244658780525601324,2824648595312893696030530920666310475072891384104685783220780604622584638942481553416983364741312848667673890234759750190,69453588567981377486174921678265811403022736296721118304638309423802275049108729571968167287562805807,69453588510942877997048985621526830946383899470350286959085834613916482120784652490420739950210294320,69453655358316969541393657428105667806192504328533326701078767873859602837547968335918667654215344689,69453588510942877997004485272906625647553055797707073127911611866802707934571679147930531977385583154,69453655358316969541393615813998408927207651434243526744274520178826903426024707356113247952244417075,8478221260740521350192304423574019693155695232893935336078968314946317551978289039673675277771316,8478229413857659052234515918910595812136547839772071507797448033912754738435083063145833766691381,69453588567981377486174890919666891557546617468819023502354329188697114372018510226218467690060816950,8440643870640544806783874728891553177587128838270751234470973156629256717696379868620520562475295641543221815,69145754588289803814379577232340946031488086874739425502969032681995582915918445684385416001141870131943756112440,69453588510942877875543242486627533510504460310910479176961294788216998086195007874597394223108039225,8478221253777206430983370920053053562339364370436970648934502597899821966938907347331510060556858,8478221253777206430983371140949394681795200105566612744632816745542482205641812934415230307508795,69145754588289803814379577231976695614195762673942026395439622887000131633596169524150701174315825578467779519036,69145754588289803814379577232340990495650354004158468154227276018152198571592557290362007152854129170585537847869,8440643870641012066172187882466626355318565404795025152158709405730659034915642253210837331003904180948673087,69145754588289803814379573751078335627143858916482731126481395314959142990158535207114168900737650082851909116480,38180622490677699542626011298058700442843331110366548632516752081708149205178265947121727620418156500896494636542365179945537,9321347339728346045431934325856712102500115375409392501620125468410683144407991314712999846334232113423950402,38182550829008197860110559833522486730614137194355273788991714824866575852440574705134624932276012667276057748035,9101175952356189843936488241794274127376493726849445977645053321175037063044184374223478797734735155304702532,74556833401701907201527711676778945628625790292173989738963707738066919178036963790513897898165957286164212851269,568963797382029457185363060870035867926761680110201777190148772583456949686653685150046805217219600032326,4720988349533279114104051098222306753395624954226260506929068012365394784129378452414675490477513185535978560160457138759,334955235183432348950657159001613324537011932664568505367285859061358961872054248969752554042073516635605914330702408,8238815992981032291951626863125895098381212456359736335913105857155636606573887072715055459607891020185969225,69145754592773394393844153303490874142145001886262083737273862540944837342454535259112343606739313764003779551818,4640544229083613867457790336774466772384633655451571060009957448146445810139256965363593141387460413991688519561695568459,76360514105272758267000447322452508273482232327747784108847852926984855708127643139338297332139919049332659167820,69145754588289530408038979355850480986340520242670334550763617146728158396661849051217599857290608763639894745677,69145754588289803814379577232280237628606032841273192318380797716163007702198066324346296863337529373031093346894,74556833401701907201503267245062931795590568943913077201031090117342927943029330105121645322568797245690012082767,69446368038885401280230627496296853534627606300112306466651326641340312598808333861570251646552081128958990590544,9101175952356189843931017503942577845637094619226694887165440992353284251307036486394520260198408684356870737,4640544229083613874177571375989075157038053622713683299716232232208117717948330710906571243177743094115126877670772679250,5527941436736179984164276650475584546430915113030762268293849815299770342086442665755823198324578977934818966593735860819,360820050377071305521040842085456277883866516007575384031409380258785661010483683295746517513041797594725964028223036489784730196,2765985240045063563446242651354296838136405,15386816557235698162646047877023069362253720321190804967640243893349596681782213772872837169783424,69446368038885401280230620035901746483690536988165745418448151657244351358750714893729421292618077364375854883462,180786691213895330036846605238414877320,1481004571746467187767210688394810408149641,13202983128245516506623520665225158532456882827,74556796699002082770026141296207507484283156883253300937381286777623256906761987301945714182767856884525629022864,957909102869360972214468936833057843474824200190173841,24015403004543193477223899436589715,33752148201164298551842643976757922,5376637732640971325651419789872412054000295937174191833010455671828771546638812890297062561537699064891437571910951609000,116933333969616434252208668891460359412122296525487,886073739766463936135585282934099888884527057478984382,1644360053834293268934271925358578165555903,343610791872621556206735088097146544833,2814859607345034342104000622520375800079051,850780496270947030184113091622970377538553910440664842034571485901,74556833401701907201503267245062702061370319800898396796515028717523065758358472724775324922682509473359765545679,29856974723800044570458016686973648,244588336937369965121498335066463707857,26773998929515800940641452321514194,354247699230681711719838945666519900883,348930787247542048228223717425398522580,2836646320513669412425570823782266377970389,42594090240179210680047847661019862,12176773166749205293149606638955310836053287643,13484440867724141226532758579488599360697832066797195507540057854515087043642098788121394977252060,21905774902142890748511584419685085,180786690877116401986188154424785019614,107066489577455947733575308234805715739897082639289666769101535,334986226591506929302600382357087986414,34238985495091836323404952289518339,670530014115197424354430248355126553001382871613121284,204715715834702798374653448307358868231,1530005232583052626827539876662878144668426,334986226591504511303081021705903940371,44047504352320326426758282080746268154015317109717065613437416269783090068244602663851777102322710455762692153580277660230569,15386816557235698162646047877023069362253720321190804967585797383710498614564185390606864716243917,126048801236881802056209326103166834149783049118059392911664403124314085434451431129047436405248205810,2556573416735712015540886757752413225436391491446073309059296604512821388211464712887129004572743068211333757509783108827488805037055]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 8520803322534555615304234817040484521709187507818078795887604305036075554276532045154185046213278636087270244552888470677869110585526667503438919734699797061478113105050466772391384677263581368815848013879465759377444331899503830899608644587884701118988368113268567071888583390933915294179776546196609870035772052057076286352199571210251192388293901222544330385956711970105715972969636429262841515780337299233867662106752652219736752152957285807377497563474315500727677242979385055128985081234640932630140487291762633089837209844543490021538932490107831388540602591911639988174445953589384919891365238148832352432009456061177514359847749506273880237803309483530570569040826203746564165776802986626934225530708863292718990456375435760314535482810223896497888019156902926289297116866546164486467071314075765417828390116377358701972330231543418091351206311580153507936177071103014537692954584247034673063103198203630488523461588378944919932752245528249942686898095438034645463410440299787686046091688105362344473359961258301289691554203977390018011143795613917775586972767322429715056506645978723844058383655166295603676906529738332498087244930643118471188572772654658442970103575062360212285505533586116126805036742092395987288191742930702839419782850819063975293888008256581139495615655802824642893027002851676206780397622810578534401837329978440083073120735669432668256940369521765260131422621143180936171334212326985247514341841330828690342674273533753565119937566342446734940854520106207041641052372943136884705648180344192309308257094114019488852429277095609787131157162410394646564291730076460141306481657035632971070518653692497485324812997197496865915134118047561148434251490591140189651387720553987077391705175473169784950645529841076798107497762883552538556857482886831890985942396855838405373937374523530531279556342055220061156183994849174356315903198236069511314825078924091317515769281018642149194112212985457753264186426232222168850881335657516085622289533864706781055364594464771664836192122667116105923768658850818826235348502848731741564908563353634764163918231109682643988994664635042918833225604814781192845220466580444143888136693061746936541004948445170548217330753290367296465701922441657226386461128921302564018872308441516231559912760806233377409497800407465004024777739653012046250574585775979630634994215467137240492002519369159758721150213538551605508894864298014078291823254788585086261210466920605647569293012273488226532507379367609136721314170940235867436780093113311446037452842492952294016618924265241137904263528404528230002971691680222868755735334699900813755950962004272004738499209686509991206945883838169758907171883031786889689252890626169068537054190487619693195238561573557117941323382180350245028236506409081734766447152347127717272157980235296063103126741419248430774016790871694230615802446555611918165148722170932835865964229272405377602334440460471033313355849412080709529285100080417657032343298696167829858050404436989622073123500486362162062993049756195771563681651046057756555109996005174800436185105304279060837659269689801843286389031320154154109395764973747727366968501533838113077107285044663533789252756)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2814900152450046574232880324222248418616348,40242766921588976751985115715249182,116933333969617100732574493059120497116948065428512,42090544034732784271695180545245267079366615177760806429695794055202374442554735443249096941073430294311911662631,38032207360698450613124775260214468718797410639686373227144318088175062165728257061257470187049693462873921627176,156867321842132405853503949265734345776,568963797081644056053834179873235455769678131476699116646227685380533690755774922852287030033115022206001,4660951428153585313262494619776610815962569494111639966895479618088366049487663011679943954270810807107429426,4660951428153585313268462862863945547992634878488509346386480087349216544373108814117488694279514683590419507,4660951428153585313268462498613528255668434081089401816976685091897934222096948579402661868234961207613826100,4660951428153585313268462862908409710259764297531160604629816243964872218484714790708640406538553325372154933,568963797548903444366987754946413187206244655750616804382476786782850910018159513169055558641654427657270,4660951428153585313264981600253541203764676621794132858749113050909290784462631542870388290059465591743423543,4660951428153585313268462862693488736464331326535822616513601110380979954811850490985292599193783940044399672,4660466868015507126258946034704166283228870005814697136978144137437735090832732288883761628921302024910235090797274965049,4660955911744164777844534012792056204907646401146743651216339036603643080462683541045094291723146743613858874,563979396199995419810574581554810698443558961560060392366416862469614327745443763449147212212748130300007423164916795,4660951427880178972670586372398900400426002809397557140970944819924697287776475646301344843018146379729052732,4660951428153585313268462802155542665938601412255324758151514254774002823993748774998350889938755770927653949,563979396200002139591613796163195351863526223672300098641200924141522136819189306427249002495428253738365532242027582,10073608164077304632155924074783656395245079445581215343538405938829351209099370876236050118368543190475678787,684648040176453510484234486604036444346966366183755617913651051110182505450210431934834778809522098434939482890413125,173312846941672109755094942384800874677311393571000733920196815716767535186424167625376421685930051264942162185059504958763803722,1486468365370321746775119793369729260954699,16588297029297078036780191126460254408539065364135294485085319713960919328505245723780918857507918,674797839240778606333220078682070029573528349291288248347866663761862408946276928220740805674489879875929577280316507,82522998080126474667688038625457901572344167925404555930820541247240278364296094817841446363723981899301476967517,690804904258063863513208422425967813788480405228745150340662780362347875722677971735024895931995578940167472930169951,37352224621794922869388885307004196211277644392956258492547570162245360225711784476949941964283919119325991943962966506972257,4660951428153585313262494255355736712110065149695957546976664577578893052213806261465781002615418236688245858,765286898582233175598733921786021773103040282632486975049159267396499295686386293711232639493379455028239999948589181884125099681507393212589157,139172205351176181163862079048638836162781777780987625371021007735308490791987222813981934995204809830,40288013329350044787815,43567457710082770975699992561493097,690804904258063863513208418350901214646688659407543009025612816579210176089210775027863069269446660419468993812309101,76360514105272758267020817682215905002868515222121698213033113260441613374861432464402312476227351336043822556270,38182532481019269939501797315441885102931717208718842082723079870503330233345178976027893018003074783888107742321,4660951428153585313268462801985085854410297865238749867642494209715812148994673025930569804611503149119808626,190364379786527528689797573576860951731489330013305,3248592836820578433420333687930,163707363415893943764100342857590378020980091430015,42090544034732784271695180545245267079366615177760806429695794054106248214556557443260324208141932536279905444994,11330145295695090796410666288185233365271651459,43161977915334437496500294198076548,38483182627596004222757488048179090472578126406308299118214607340589244570582290145718172097456198449928119362695,99751278272011547761169113948451404512821512348808,446104105512724192085255305,850780496270947030184693009000118460968403774504092543313112048780,20446451664059604868956127637316751,568963797081644052571660691441266520658373079254070139168516993459810493209891119196724549735317090968722,27098557114181036642074975015216275,108163253709872121097180715344840718336929064068244,74556796699004270321124101234509986305103292134732541068049192898907722808914439571878237426445058354166743803029,289791500822561956476607513468725765274,76360477407054610537180026507304425251541562677675355783588714455231240947725951778505096258122740386779644404892,48253119771931322661677177631220487439200406186096237770431725564137916944881167951862325993353245499187364209829,555406625929409567760572181243700776641706,9913349777689701683650428313036235256106620863257225822042762438769676755110202548472875738834098,47371563053654512608435,6694332663857071233732945315622353086419219979769395389636,1742442458415276322546730273846432054682822,14274088619338024991769347297057752874228425927,388068877769407265973052617,388071239078751689385288907,42090544034732784271695180545245267079366615177760806429695794055202775872313161125764501029770683177344744662222,960902258222614629489396856794640301671396597836129489,26123742508572972950739,335790818809218335376866504249443756009491766776438174059580282882413103958604654632931433464784953345260802506542255428329383124,877118412492851883641872908759770636015395602715381948600855667929,4660951428153585313262492858973536672247407989914454497084455460880883471082572057335795038905143035624006875,520872247835268046897599166161344898446690850747720925,180786690877116401986188172019386983647,74556796703484306618160905408605963991796960096317170354876215271816807453493625802488359161187619219004213798113,42090544034732784271695180545245267079366615177760806429695794055202775872313160882375585785950638089980950455523,267799244702678955838074666898865794207077480259179778385953990846697311413479,3307929332865723853856846685422,568963797382029457185363068280729579114998187017877562213801090749990706745004458360056807500810792576243,5476950207681667727348360914169,25963197755236404044468907309573371,9101175952356189843933504302375815407523561433360565052604450584270252976739541590362119840752659955051504893,186768216868048416360783676347496113406,2009142084206316353665429595411869469877503,9101171472046152681887956701197204598605818980041548309773367215733261609617811441161846906408602900631758080,1219686991570862150468904830243320515011841,29856974723800044570442618154558722,29856974723800044444341828588971267,81851808363671560590140411176162909290930966701316,82973954967676760689295669172378905473144649644813137070380852844391606069568750834458646557163857154031598773512,16414829489969284127477427242859373195942208777,4549891071638355204385110300131858758770992395,110356576607101797107680383093341082296983585301774,315254081778509811820292593470102280386844886659187256670696222469392118370724477559355514647601208080082008443266319,198362920462155996860530516049578899295884130852095585622005201477718419097713123964470066820951697107513313682859640267346910041067946616080,94535371519142699431360516316056649331245822085735425826433899214250055412924474701239232484614305147841801864348778342998007114263225804049,2060145019191591904061881328914,181448059778648693757498328056246412563,16458891953820091007365321505732923084446475540,2009142084206554078047524597867788462302485,373125928686189500687552479098627450336572374136863566064655780784519463956672012878050606011972074087835143424288022,4415972265571236923769334239126186433024468247,4549891071638355204385111628441567045143864600,85508105368150102447628187303475393256964313163033,122075109089668342514294945797777658771244103200186483754020885705837054784741498400943551148429861137811732597540063023851418244331077739802,14901702352332299249825190377377764402910035600306441596888229253146785191628944619888698121838209208292137907818925844272398940139267359,348930787247542048227791371861170955552,40242806535669791162333527121765665,426761587546799704031470883,980554908393378670689491461415,13470592097883467783105317977890454580750656808,1747759363501921314341154154637757568361770,4446975634582358083198315799852,4605880581972160249107223049641055449578011210149836075299436345263583613648776703958418166224821240164066608,4179560028158991884237173531953,8032388858218151860399957738628403,1154293620390724185637684026407258857514293,37484279964356260222626800415057207,362233777308136083177862332057240380728,10794862068739646590345097698970958247701357882,1644360053834075383029894745736218262578492,330332467688374718072334730655377564990,4660951428153585313262492858973536672247407989914454497084455460880883471082572077147671370749685950708819264,15992304249817780566691763812348352925082366500889648320856434186685889810832646814158639208114660523236819326148928139389186342844998978,20991069220409097473000912208374218025679085672171016049006445466971253359812445723779356334404987445722676311382999859045703,171958839053591326498823472811001594066363069826424964378417795741520292578006410340379155457054886980820046619011214844329305417,16588297029295620938761147413195433071180618358300159683641045783363925004060679229800442698999114,28559851377683301132772476497962315,3550906373525001875504788991651869208325992099690565764059438983770318460380259411626788447673111800633651270269574161740,28234342317245480720637465658565965,194755084605172463030075587484423256098856353047889,63579335717406743266675053165328803386976068805970,44045416305794837099736430918634799546370424317330979496021652863621296510068808996062807313603735057949946780773549573514580,42090544034732784271695180545245267079366615177760806429695794055202374442554735443249096940335434430573963224406,1708164923426307445814865016651774828448516799001654434385291412032129150893878298577245605346879259834340186199930137034112511354222,24015393153007870083274670648599920,104211139471800262686333307270998343933850843554103153365078507960633676876388502297929489339667531251502806948889452373620804753136193480052,334986226591504507170974276417211868533,353595012795028115630153512276848649591,14318020388172696730525442357800960131483149692,11196291815866810011968004041531986138970039677,2562387610757402107871946129441625006127721725663685071407579299015314573484675870230578796681512540439972055074639816066,168167545173329933933478191728276841865,2562387610757402067555719516600635062431299827009315648494109885751942787953794914396790011286833974371051896810122618276,2727403084962364701915673881366354912489885886415628907795750871248656306146485678,627197981398296121831166454333741472354033815529358482803341657740429029363711838250819953777842969486768,334986226631124637632339300220736906673,74556796699004270321144473087275187010316040810998032929164459854578786768482754425979820933638969501620912629170,69453588510942877511048245161737989729022946780187374359368871861660484419590872332943856738536367561,233962301564954213651403263748223280586,312791155594304672539232308823900946229396665362078788996493118961930570957635634162057651610261558262264268494841324,21156353388898712568549004100498669476852313798711352859367986370366853247372886261492479522058687809458160028649894327723510,5245174737588678876696554627308931998268517354715386975263251950760707641033610458543529764154617912822844373211338578481954683951269091823313652579668479550975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8714305027321051605599100892501003733634011202826900631285316825039391783535597046646240978345378550430073788074451117953434811532552909623545676934545109914741841352546032009243113599780964192252298579902181533223270327106109484955479661361354450261964091803829517952579333221419492791916854030993121025644235331871794079059488796392148122070984274630635299995334378573401072206492834886578125687500921140108294546052087893843317596193904547403743289600807191837376888395724329691772559904074289787706025006171317110371657126393309036456037740762453446056072950523298978394598907344998117085718995228767024576998584173336600864193263935929408587677089357250431938033436716962909451480771952973010690641339005578113527829778238117335826330374140590534724591257843935696522547976250268766905042246789200725593033298110720279427029207693898424622656919384024904571157012135050884814859593184963938955621054834527208797393990394924477477767450346267981853384263281584271396682692854739857219524963858251545001812705676247065193106440019595299025877963895390900176498721798153151329563368295038613166524567253320617328199422647136691680852484896009898570020684353031684915009682858571031925649033029100428255754679332146004486348759953850201403948657171668155070710591954008814613943673208765346528920947481788822184245374225969992711659751574182671356640158886931498438289270421058892793128841112442778058918438032038519770414111003588960498047730816517339580397857236399476499153395639027339803181793383683387015687709843139806979051508611590823387312484368938429424708439558604774791563602459138952606683643393860070358323719963369836469662635458933503697858074622780812682716905481170491926308213877798721010598195760163838473270508290515486118187555640393290925862765769447757689147880699754857116936632486151964232967238089652703978313196611407843993077521462551310085050062078338696952601136484836803568343552553290582810204851646074718000801997826835738834103822999652534147356673672801931638447028537963557963368229667412502841233735056404762973989940752476608246688704135266904102980171661718651279234345191983200164845593276452653995468506657312725985384237984424709192067698896640899613871237984267958896088610719910271358126010490995069063125460514934711450986254470915333562700891317384755414933936990065014202761481198539889069941462406802782098193030017334248756959212921629164309198641448575572381203024126037011741656627093613381794658595322919464052590128723984372609593620925415035574315716546010568755119736805808474275242776191752226089509561345596660644835222736663009978657460122706679099186145838782043833712985191310595460826639722543396934324788942747784762726024853346790268158459383318776550649450146759319435709231183049364916448129693678420620804941060802194636245322546406029310576646853699778930823816789616049473159801529149660734646630398522864930383718119976120485462517953992490176849767122047114083963175624181247738874039675392907345432041154500131890144550658044192309665500250582908327708933120427716306622383663249708342926934891940172435493418770262196103417970118762346664652117063799800867824253704944661554335251423739397209774146586419025658364869029080677971221554329146712423076347804617643738443191315207197447312170786720966473796558951143349251139104854168363477003799348806978564340653024450422299044789486523148106586728503310063121740482684097373283408252886246206878314594055702616897416953861125659583255438983144099679660858543388558901430246458699470274358675536)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [16414960158396883545060615944640194498276402842,1742442458415266419026415990804232861689507,4912451969686253803995791795880,69453588510942875143413111211748522187260024240319641140669428366268439034515070997653360655223334621,8478221253777206438404920802215395774812014677773393693929373579866752811830453002643230622328542,291121297022968533017237208294028420832,212690516020836410021160787351937492705,51971370110712610904786685908770234383083703697670308008921384691664397849137874134390193061698162039883243799753960837696795391081171957033885254133475,3169243775968500065764688537317,3169243775968500050368572729064,25513157709174282682218376104739414928141933905928956340709104,25962742157029449979536206826612466,8190643958062047284141995540730335477333029005323231405813,290370052970161854091564477485846026588871671232440055,1034939117892725394407149770514286756114308590540484061013302366072129330327808013030150743800,4605846978418054958633634544240812314914170740027926684859641592553332069987417749587054198718650481038141178,4549891071639085450359005602841166739734111995,25962742157029449853411226125379326,1017796326450663813898155357799849828476367701811504897,5138005863614841830040915593902010141524245016816504691124974859718961875308518145641913131467947397846509315,244591987919674398055284643812219463428,27098388734991847698855394204133125,4660951429520917401658977573030486488696275579348431890784658310834682241652067686356127014399848966351070983,25962742157029449979516414812235528,3307929331389984325761059301131,627197981398296121831166454333741472354033815529358482803341657740429029363711838250819863686058944341777,312791306084541216591408703705440457442902729405286196515852062555759315286979576741921677427146644206532913208076078,38182532481023097728443463180908080643978880725412986834898515632411529516273044255645769307802521592378496755508,754366868239348021580761559479508548440078272227485525,2933674095338252765454455577062785348454803867805596589650356293137838800270094099739669938888005157513721022493692132734696958306137,14274088619337862504664399796668290998189959005,8337787506283837963453688691096369794878494285232850708318,13167719534055773013239226659529358537536156192604353046369,218013838097109953447653581084436997986,244591987919674398055266631612733237092,167493032161151198563029331050541623142,13070103765463135331502226614322835946057890073998031693672,26611551472500956498200073198610282,289791500535351403258168309819045750636,24015403000916268444427422236157805,244591987919674398055284683396248676241,12721086361303743003702796297729290030987651801037982588510560053788290634324768346915220866658634185974463738878106979201758392716732334,69453621983519533276906793418181446548815366324133208571909961927498621674924744694957641355384432568,34239074626770975269766216101767100,167496764154242130335121987813271578557,233962301564954213651421275933482198974,1419778842228910805587661347551124616893232966201926440597562749644043356635975979786301651098641025075425087690130973232624799164377,227993175465513885351373772585879752683831760804962135799977355707213070084062,5532160066993850412781651901165423011050099055378628790193280670810878548635689495547767388445114814847828591954653579089177051062903829390796520337439882149598543031644708446929227182373552307415039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9355418280289175874182977109184869844068486446601138349339059920002187262080825424400916831044780785830277189881263457803911511891630561390282954178466947300191003951150801016724277653845003374524556333214413732115416450090020935066685470599307183494849707322281001482710251997750042204874386152454329577082609759989058830928505555226697388113439983178500022319289516122434196454790521798308703322939966590349583702844487074814569710825496921946815395335125185729249146748771945552606627516652441013157351244085523872964966547441325548030704560108540720541714749342651053953458535041691122027227072277452672864160755577383300971321261871689371610941835445599685576388870147486147223445093635154730347447710737221606685199585146092109768598006445465925327541248268374803315173646379099693944419638150272393014002719133886130583368991716554150210360882374326690209465222381129310479753862119252692884242629823382918759117621730734203857594167021755371704190721065246333732912133851811432019199462394859410977279146637608458802983965970005517137648228926673914824771912821561567346588907368493333463408270458562223172321450273480627451820852903405046762144489244531201670974064272397873849353371970496281200133541629432717605128534158777900410003396002849583881461629493345725406767005464553539526465736951736626623166628318980309528191188253085035409663363688543433105221734808911205195313827496949561426114872703831253379829695398883695737702091605211534124499434515846804786283193943851838135082718361914053912574765122913142774762326059569844863384338437132132966822858757188630153599775385370259098016309688581462692695540200051190334408704528879786438856479324647718902582542242001029880653896035116578311408696952164751595369568129367199223436900719902254916771411595645874399265919152722884983762018752151323236556903027499061496389841348148253146731424332554150349519270286734227220395572534742331241012476198107649433834408981225033226202365419438582534769847259870946076170329799344819560646943745198880726848928228767665096631998211597967988041095694163361655931690344389113905578095358270837022868932693760326097533626848676968254377665791144868070697592222083980546030227270079704213553105983305463641650747900437439494537790751698066657526490813739420308077463386259085749946656995422655885692876657541434717795148893561734975167322720341682326295687536971946522343660896492118542210396150642028027795551484310549980039611445011068840141284419536957815302329478838537844835855094200653000988809033679492646741206615571580408831944965284782671709921952134524966956158692437413351357556888327455569980167187066058959092114132969440175536842816118076053089913084738253111757073505704760450138210666118056415801334947565128630667566351928294150706533385330872187825687724910960872055018967324528631461994197261950695008313667618615387995796995259680680405535011857952117796045084280263298706991567065877341781)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [29856964820279139865489271227328536,233962301555033768375591555938642798869,29856964820278106415418404123224395,40641473009621571032888588079564367647874733614913221836709971304481139141,1034939616672985751581458065472188794442499228005362732060953630230555328185674552926005209589,29856964820278696837386727805331959,180786691055417248476049887996368333304,1633827694752561138888469128335440169116224079671125836241391448007210684758101646013784205818,941986671073048572063879070445656477575677,244591987919657471765212089342911490558,23417268880962860988712974538403830981793524223]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 581113340693562546703428468137721478643027561490800480072885940815372759063456316527547353370792953575420833905301888794540314064831264411234883625130706484988027111879407635777569593685624602430476451592298896481362466418191106612963262320614534197699585762085926033672993576348477310574091630133316646582003035871841845277901330664266692286797305292064146701659230122287903854594579913924918609547915078975104843916767645159105025254470693802254768326745670233830734341308919395629105111697447314864396704341841418369470727367701474119080774576598236994872188316308168344599715098399504811273460456216319759495086613695956368519206798529044589445758008933227123292062248022673722422529121437448380549027223461118705563749538132432065635909257388811900767770148636539764597942521024435590313928154549456230918762316853623894810755322012782565930856255199670520767571645690038466863289686355159879977631351129838019466357172045846404813996056188132165121184326796044839457417245689986299634175092018644605515054852807900392724360556764982128565474201176326734918661079252828044409999232284371040122136946606006589332855102816681684452513797440613402482939755931891186425408835233629247195557004820026325808934057194827632173552409694027702411129833370612263525947161875536220456305225192927709909726335611209406436839842081692117624289242580310008946568820598628210845279064671943264097964065403065208510846527539171602474685253779181814910868291878229336226504998005687050282128669566281296205937406414223176940672452474590723513293026343770852164786506585021322221311658161873615920126269133733220236122839466975218201882311669157283813861843697007898927779608604610874006038444414137675043216169383858211371962727261653868479143193188249812744037267803604386171239393926870705831412396377546944886864149918613178444648426251439676076934260411412877520148105584486572993597333307721268446883547172645587461534813273648183409681090218712862482000362761115617166798259368236036448312056819171733519688064114036558243151317500372354951202698159916784966749243477085911719965285581951923255970711033025924754990588550954768866728922782804598763696825024995836556437485334630918140384156766583596819714159182896518216611241129986670269546654573920155406337260150750840756388971783442723892938256637381766594918148199928420820744437444643262750816181214952541033020535756554888787080899608743399173549026043639620193951988565370518344768657623194508025305648569991427409487131401598068846707129905435393074592289564668981437689654381845464037812261691205451542163021153680816318738086260806215757099527975147432560984690751492249838659303851490858121603592476226587083049115228196812732656715427286365463057433739271576540915622435673413746059632242994544024861072210938708227750420012410704751698419669369866597453352)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1486422505706690100470352123051400514087424,285804384990262908855224656473099807234,26611551472499923282298785941793284,204715715834672573900997509266607876614,40242766921589124326005875112585736,12457369002332288470301531591769790412138028009109208312331,70273907754914997984710537405506648847294473005108085259851311444560871827520872616924299123163769357,2674044787859239593324167932430,4337685633254643532393432104663442938941252368461055860686761509812631779552864753276683021956296894282463990889725405711,536890516939992131396125488291822406579387996932601160126204934183059229566932154543722465120874999631929883324688912,334985983202591685039833437221043317265,4660951425692827915688250780347548794383901323714346621139840960549903474930672215303598519269576945355041300,568963797081644032676788425335394139939441079554973967742367945989381413879835872436456222573203806071317,4660951425692827915688250780347548794383901323714346743745478213545012537186703483859787212032182223374494230,4660951425692827915688250780347548794383901323714346621139840960549903479583132499445341322387305918642629143,568963797081644032676788425335394139939441079554973952775859492254626224821293184649048914448493049915928,69453588510942875082615774577074479973076303656613036460054458651438476802583715065617852328698817050,568963797081644032676788425335394139939441079554973994680766125272584002210154709062689692981568932522523,568963797081644032676788425335394139939441079554973952775859492254632870961252297351638867083110337587740,3046560694210987402954360281372932344644916655928021618376563503538449132852023328437978341033743365762010754385092651549,568963797081644032676788425335394139939441079554973952775859492254626889029623073157177553621774529309214,3046560694210987402954360281372932344644916655928021618376563503538449132852023328437979071299531554953164015753878415904,5871925420731664713756378280398677962579145813350354650721003288322777195657644640045305122848888916482828833,69453588510942875082615774577074479973076303656613031344709410675613552834630515704229603814513158690,568963797081644032676788425335394139939441079554973967742367945989381414610081851166576622489184124381731,4660951425692827915688250780347548794383901323714346743745478213545012541839244897639944621831606985667226148,568963797081644032676788425335394139939441079554973967742367945989381413230798765119602769006890959612453,568963797081644032676788425335394139939441079554973967742367945989381413798706234020226191370131072985638,4660951425692827915688250780347548794383901323714346621139840960549898029748187482393305988983123144467393063,4660951425692827915688250780347548794383901323714346621139840960549887141377060010257350949086818116374211113,568963797081644032676788425335394139939441079554973952775859492254626224821273372770650872437536618293802,4660951425692827915688250780347548794383901323714346621139840960549903474930672215303597191067974840443054635,4660951425692827915688250780347548794383901323714346621139840960549898030412801480285763925435026674339129900,4660951425692827915688250780347548794383901323714346743745478213545012541839163768001528686948309092555401773,568963797081644032676788425335394139939441079554973967742367945989381413636446957191012827978555747052078,568963797081644032676788425335394139939441079554973967742367945989381413798706234021554392972237864020527,42090544034732784271695180545245267079366615177760806429818399688071265976825904599926740658276703502214549842480,568963797081644032676788425335394139939441079554973967742367945989381414610002618167621209945521346685489,4660951425692827915688250780347548794383901323714346621139840960549903474266058217408721402976842052490340914,371894615992552173212202182784781780352162677725588576461982579812857656838426278795261857965631705677106348680129075,3046560694210987402954360281372932344644916655928021618376563503415843495599028252038841850187924921934499041375980464692,4660951425692827915688250780347548794383901323714346743745478213545012542503858895532401230081908410895411766,6752628889271852174214933504194679347845040254101022790397933307417756335216508684750355994835143870472366647,48102813046633797335092250873025969869448472971349220056127044851421134489738974407002342091583006095151607163448,5871925420731664713756378280398677962579145813350354650735969796776511944201131111277413788970249781388618297,568963797081644032676788425335394139939441079554973967742367945989381413636466769069410743901916751833658,4660951425692827915688250780347548794383901323714346719225549559690790808770306461127455620383684560869763644,48102813046633797335092250873025969869448362502966105298829064575193185846895666063584579804168658290450630814270,4660951425692827915688250780347548794383901323714346743745478213545012540510016901855027420726197821280201279,4660951425692827915688250780347548794383901323714346743745478213545012540509935772216612814044502032275057216,568963797081644032676788425335394139939441079554973967742367945989381413798726045898624107293494762121794,69453588510942875082615774577074479973076303656613031344709410675614364131012243329057478891981089348,40242806545342526425341584798558789,8478221253777206579222576651162737298823960346813525158618620195233434885093357667286209561471563,568963797081644032676788425335394139939441079554973967742367945989381413636476672589725026944115944827469,5871925420731664713756378280398677962579145813350354650735969796776511944201131111277413788970249778972699214,4660951425692827915688250780347548794383901323714346743757451566645493607852228060834318473468999432725965391,1137859782614925112916288234857938339220828054941794594080576927094704920912940496493179780911458601249380,8478221260740521350192304423574019693155695232893935336078968314946317551978289039673675277773427,70273907754918976570601815698643891905279647571828888909057690226300395539336017892900399390168033909,4912455596463784758249345559328,824295518709942892360221375023764568828738619286007641879656043613326847071131522176171384502877696404258,8478221253777206430983370920053058498451203734295902558980417160082396002339106887026802021215033,980516218044207988565208050490,11539956782058857182246172174013918030593459771550360322938506641722355799298553029318201442117074950341362031857387374693401070651157310,69453588510942875082615774577074479973076303656613036460054458651438476832294276008466963529625348928,9321351819491236721267872167942970631965431572611867806024560984411343373072797304806466809546915432825465670,1034939118499831701446059441562676063386369605893158942627925149218910505765406915615350958919,5376877839067591138869144039183951349163938855298107162164979438908595505465979869537809128651204492982734189595254172491,76360477402574574073269235152312454422640934286586635327363636999123228693901228539383665795804700493334695750476,69453588600582905108018420749681536914493416146123328813541139343845910440958629417975901922344938317,122767925149701813674780746209850062749311513680758644418896759944767472941798886986425382654600915796,1595389806252153703421801825166832420255186735115381589,8478221253777206786743711581165356284505085042071385014400920838186133249558746506468021588044636,4660951425692827915688250780347548794383901323714346743745478213545012542504426803001303476727656154669362013,2444823141139631960804042198555007243103076,199441857269599748399471329141706268204088902390563841759535469378538282032749567705426789,69453588510942875082615774577074655219312260991352033763792009143947130269052546102836172823187270502,40888090232352581659015766479689126533110841528092433458082457053592167990708262210862907833116253759707990305639,4991221952191477253297823056602676578748882022472220881113581183299825194178254664411976053847198942860782440,562241281979023467908596563676886651559815821551493640582026617517110703701546209702787134557060948634473,1747805223165612392653747998189517231205226,29857420399139886651762124353088363,334955235183432348950657159001613324559244013798133214888611488183027040179882086025555542337649372765114240105294700,492563259969010265800941498432488682227994064093371127183074555405137128879301688345288634392554039973474848817130349,334955235183432348950657159001613324559244013798133214888611488183027040179882086025555542331603415429410193106119534,334955235183432348950657159001613324559244013798133214888611488183025578544304168990518623049455975037654121675074415,334955235183432348950657159001613324559244013798133214888611488183027040179882086025555542337649372765118639225547632,4991221952191477253297823056602676578748882022472220881113581183299819749660383949208438299953688043988298609,492563259969010265800941624729714589984252447918216501986500945273826675074328625292246904836767832255650353945619314,40888090232352581659015766479689126533110841528092433458082457053592123389217865393045164967089388360396729068403,40888090232352581659015766479689126533110841528092433458082457053592123389217865311915526553220612471749240531828,69453588510942876296872765971216910286361527471469744929677762116515184750196050375470824169207343989,40888090232352581659015766479689126533110841528092433458082498958498622586358934447203080060238158906001759251318,40888090232352581659015766479689126533110841528092433458082457053592123389217865311915526553220612456353393388407,334955235183432348950657159001613324559244013798133214888611488183026674804472753299825991416441193820473309022759800,4575717769086439512511479327609,1366734840804053956537292051786639048027002,28559851264039846546127481236925307,334955235183432348950657159001613324559244013798133214888611488183027040179882086025555542337649372765114239836859260,34888101789465955160890588653890429,40891843652655542505694842486270846,28559851264042208053661078337366911,454392566466253114062877999305173653905891973461731600100829752564646884299733020977770416989507959280784079891573632,334955235183432348950657159001613324559244013798133214888611488183026674804472753299825991410396269448385398942313345,334955235183432348950657159001613324559244013798133214888611610788662831717879101141781976235232402214779990136957826,40888090232352581659015766479689126533110841528092433458082472020100443319491895842851513710174116087376400984963,140904982957844818854110675392664808324,394058244478024067769075719151828745170521890581292810699792751422841933739941678343055652067815911216709164754643845,35537247895951966520913191889480582,40888090232352581659015766479689126533110841528092433458082457053592123389217865393045164967089388360398608116615,5138005863614841830040915593902010141524245016816504691124974860120391627753486016022988794939191949474769801,3228147302843819169418849622162766456236691485050327524253212807163992554561231375384382064459103294717013385230717922186,3479275619725248328994404160306048305324993419,43055799326620413557194409588276643877983390622843532584347768329494222957535119685944873117251721502207277825620307022556044,291109219538546921698078645751307805676475120325052969729949507355640011809670877488945788055906761539201404740867893394556431245,5376637732640971325651419789872412054000295937174191833010455671534523420768874548647812975337762349867499115606146395022,5376637732640971325651419789872412054000295937174191833018683596570567999482290632209939150327109789417546521653819845520,358114513591095308283014596809422039606299300269237864947553258439677587923595471159627678086914692079311648253624512526405446546,14901746715047405092077019750705280611724133691429014130129502649638312351653014941521429583548567033424283764348152224465119196364254099,1236408277864387536907086965294305948434748230786412564157420488822363152656174061380411354358254320298900,13167719539171786980137129712203251044884606001585754057621,5376637732640971325651419789872412054000295937174191833010455671534523420768740755068316232429613538547306118153859345302,2743953286622677802603783446541216354789326961034307296367508123508631344588463578270631958874093742026497089040204016535,8238815992981032202320551752522194440502758410214075929517589910404955291359690925051419108303021948356635547,40990090186672160080183899444512177246257159209271720191433393133906286840965124769810778673453922352231089152684205570894748,337644682622688423273093164504631356379,122767925149700321461985895598291291019856508641329885884039880959691897758747575049708296297924111355,298447060042296469921267352252467260412,8238815992434152771529924543146302648070869534475192515280179394244122699450157004843971503809311054674111487]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 15513628786697836333198186299356448813452060402727097979034035900388203126650972978140443926150234983972387577354985713296908290456439183407743527484451380850204464695835835626219670299137679269429823698818884692759739411551022972676160360604798304276442969611477652053946892455948407393241537470417679403433674851582263383322829616220202991445920929151375441671609002209249024889059748405402606490031385802045830935005782933441943805575764992131623876030634016678413852618207131623622477144417514438181702178635388752143022753297657471176501095793084607064296387733477844873800260240629834927065877114685200813953248156799901500744769844527186190150762652253457940044625847357358454942625272571530736723516387938541989914389955926103704775277239043097242660714059077565276880307202604232144512553614674450817470045654209689793942585514546393040504858650942432989134641569663766541887098647380904671330931204992407767059110908824564416753692208461029324795054314144955489334310446937416010256692674952529868248931650754933961620318122107646604771339292625838962681366962530493963316155643930774494790230027250683369480156829740971239211938260916135276544725615449527944701926551566722073263986242649241217475291077918342388150108592272201484661457816665983199910943018191032350872264262988572489256300369818457591405675723752888481635126017176916741233073890534807576744990918952491081534898890889917049866238053337022196060264724025115516697130978945075991632643412359647417775405961006623491750999120217005231080550150756737570634166352685983879013859886896193561707769973927851332122505135262047941300358146127904864893710941629901182697366441910980028247910608118252206533139852281190914499199906877365327521072467386934174214196648733776659541486646309790456576921628339522860436497986790411143242144072008919908070914446370638453375502600244583505799189731245780239058732677283771298947184480196816702422830586894809311991174264984894776526965576072155353609711121309497155555629289732485211027579025514277895198945753298344127234436545303635395051699059702318373982942756986658324454997445843692355887688170350368908931414936858515937521042821604836312611204215150548322953241816647493868312438725540640138681854319503799517799430931063112987061566160591404286546579235418715615068042915091940061794044644870731139344314360530961216068710428595905221521547456257658089446446412649446606501039436360849440777744035958410145715694390816861049874943852552070374032061800349491314185474865726541875017365589505057457602235535042459817837684264689918706147757815274214416712027551892447742059244149720852929066605615916453251673009716403712238506459688415311722777422356759727031683718466578803761711566416742970689079664305395120375828446117678519595132186770918367844565946112122685560386228041856141256318536990443923715725929517857322852174565355577445427355136280275646350953610838608355260972404882949359561513659214651000803452496327781860320835754122157938829722879406815649207396649836831102822277809650781962659156806519514117982830045372350463381979333233566986890315024935783010883997282652406089422775618121398643336547737146832228685960276970541505758992863650545096256571480593289124483596327412190062612244654501059383065953150856526249026475211434825552026609014501169038806002215022422951959920506434473657731912517101572823659783428878075948246890328870137203215616830873854258145722529316907038425480431041)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [40891873363220765341768491141442563,40891873363220617461566728757324806,4529458891801735074450658723750162647058088902808206800677415492663482767326523181740147507625034185342858282437913455625,9321351819491236741638231931339700018248325946525971991284894441169010106862122368821610896979202143988853803,30411328604551644506577386296388274685225749612261675797544788532784010338895782089216688845780915657325007850160648001531000,1921983935365441807634401953642822892629220,568963797081644032676788425335394139939441079554973967742367945989381413798785467020509805531296488860901,1921983935365441814892974800071802889546996,3560993287111113723549601622057794330651460434546678798474082127611165207009813452760010305942037432011654660150307958105,14986318988000527522215075146275792360822327715006089585454087031212389863128366094935094762515803,346037049426168296229110639029778715941922690467951621763971945702971149428115681162557218509247458038124766522617184,568963797081644032676788425335394139939441079554973967742367945989381413879934912475745053311481195638113,6770976878199772746307820071357096044807016454066807033133950122664077346022918895286188111160864485046070630,38182514079275646285318150392607119723592919643867927520377577148825210680045640338983626712785408129636658949487,14986318988000527522196981307116278340765713223248932573296951663365870544859999644619164944018816,69453588600582905108018449697703846243542272038869580985518102661342076851099639282371903900627348865,37159741609703309695206128017845635,14986591952314783076509288871444247595771263990852060988944055411209132259888479314451464722689501,14986318988000527522227739906036123819696780791491414825375538435785194299820181768185960261070318,1005714842826434664493398843847701669148564378422445006159516336480145268119317137112908697993310808157695]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 54256312233157177648870396416491444608006183889393190175573264933915360371290717793943346186847978672814052079278001020411005271934778357462953354373369415267182439780401708211453198441115585310398642267388124946877485851920110936937505725477350385853737570748923276317448244367215194726259954722871410647877689704175314296634043600162505659533724056766389452185969322569843668558060386568549178513935741043140764704842624216840727959072013876103585889135921261852136717116922547726700702735855398680127841046909437903167636526803026685017089671599458565646476032614504638185690970576437347720113253353391250140153102229313588227577629024686891449340263604722314399689923999649539520662601430790858399376989121962084797354996859557247206890650441828053501202464361508533504305805012589983026350010583244905388447161398173953208367151279287116820613455294299310658202484706734058121984999484579810921234083510687078204191997495005564710645249184439536450916760593773023059498258774791384116928915790923739304056571794603451013295208197217818512649134632932106306190605996676232848698904601961067992794074013966195070937125412169418474991092324177963495056132164314363460859367473213122289488959368212010771957252954967767496219287351402479290671398698744268741041609807509776110396192361125516039861521858947972119247931323309512350081513355583788805532981215319050872280536736838785414144392990271015773683572452825488060789126887105272428979769241260377305212859862187100396564471579736018636576668144236931695487605827870834985660870263030562583616764611375880162883410838478928927475567057781944404267438970419594244419488914701713596285144917473472527845990302696945187032545791768817526647148149336764850357103268045878347150403067869261904256734706525058159611066498976448546340313293272380555473843953496003122372564420992042369172959190840041226259919801904748822147436247210525211728354035081426270081660785630453907003222395987579554234477276993783509666919393854980646137243576050583635498073796171378968396517065986532475145386290973094734889057420256979665302079626941181566719731631626273205729900542437643305692856715110430393756239744838973726606372894705595606062065911506355194231958923119561099012547088761175836603614127454980081436866439674558120955046922401174972545844620207626443544263643419358290339179226044449651490010814414963620394603118845749438339326268836274221628619399653402568800286109232079776912742229993950891244888358397347826398050750192263236376087649158446218437294133985066778155782189871788436241883058156527277900149374324240612909641338040268175821641830725151830997739380735449847294125035211079283025628827449103866533135117696890357530263764672208288336595477705458736476100308301562964314336486249073927066979080124894541754482417667846520603709321051164114731908527630937838661613819295696423413993903569714673747974)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [343611360027686931152521571837562433041,9321351819491236741638231931287831494649888456705649416539244921070705879434201798350279807180282494659440276,5890273409659585285865677242907919080408484404479378225880569518786476243588060074073998337267481161119149721,70273907754918977420541716171930537304581636582338010435021193362491650285123626315934170404798705306,2562385146628635624113741334342189063644894992243116357332532985862509918184525696362464423532600005095413022907149954717,5890273409659585285849264847561094658105518333263700899710903999439302331111239229531084314949883078360805031,371894615992552173212202182784781780352162677725588576461982702430468262934016412381918399991136050481981196444217001,388075961733464935182216877,88066000864186343800356661137207883472475207937713,719027515827586094464021587837047687932267516873313852736659668986752585636902637309278240930895962943167,222056717782651232029220894902464936284430687288777877445932709446097442887698964869027578053816037280103339233477959021288861378,82973973315664321578177010310100253058923056103494356523641216387968619256565271770330853953465922249794657562307,568963797548903444367412498845613770007550455335036025155444992064730933896005975303839654447850698419909,388068582621497687231540934,48253119771931322661758671007124358687364706564229228744798168061176321198353261013847975281652206419626105614063,5890273409659585285849264847561094658105518333263700899710903999573106802301611721513754129111968759272288004,43893620448823244052956347889725197,10714344916158707357406937894777174111560304178535627033402868447721431093298718544573240770146068,38483182627592176433738434212007695210600704800830009782529614190035040257843145410911762131884094390113421864725,38483182627592176433738433217118381367900867470797540865245305249385960918883502733630916362504098447893901455126,35534340885145104439681203564354533661597691382726626517381503539147393967358870651331463410839247410164461438072055404801815,4697654129344748099821585782509767434443509335580946488507965504283250149567599031771621152444747758893641496,38483182627592176433738432719795144959018851012581825495171113469310184401639457048367256375902863810422347247385,4660951431708335000429169179331841087489451949245842932427031137164376375972830232514355951634751393758293786,38483182627598191473482277526094819659102153949707572371624367475072573268478250821381596949860663865557962043163,38182550829012025649015548110971415989147206455697108174141011254239008792392644839584102990778402041736707813148,310063016275700929677534686763483407781770022623934463637930908191820905055398955822902538372261178591667084507019434103664652061,9321347339181466582048733194971723465488895222624147272777159850758838393515949027073745725149277560812711754,48253119771934603638096528095728933471417851577858626680177699818692676469819151730611566766782148588924188077927,719027515827586094465175136425559334401637535790037561874985571059876563334538063803297912584286461079410,1682989526779113743841427031605448751416585442104855374978837099894583040365778405029772481932438595881112928394961637603756498447163864098385847,620629850712984980283188593930169405811035058588260804716653867279518591581403638152607404325760854392578129315082205,74708332746279746897994458035201822915429154419126708384970908040923573694108621929727660652590747890369752575971,41651539625127598568035834351439177337462008487723714220317191959594306658538230422514815197037826798410416007394682829123583]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1437973838356784971531338504738517953664464936684290027349283617094054321611189175519276361092689862847395754760151025773016813339907533405316234928762058753137858535628497848036133963082560821011113251884908551374724865058054778447890002200495443266039552352993303845232952999939434055205180753323979044790529580599656886922009699028990652983148525188160168787021665511876134594118092172221245841852773812776032042491983918771286236511627503356523143108150287813655957732712613201885502831460794611350827568366301335129878865457041604535668361768247148620744244386194930391621413545528067888774568962356662012266914761121405212956209618246438551245633552880907588038604815765750773833149651723858783875066308268037632106740380120910921840937573080594955631932924166158890746798800373003372371705243807207493942572966222167029258362840253276065280369375061823890817557863836151644048831553954631451711021170414969131578178750838776314089949142154665683888857218464049369939422399546443910644965835323002069046148087225969139342680047309865293123313770277800188928529121270675197900861918522492891641529584176546118710930861115526520669934916295566097967087536566111756640290381332376109379498198155592933614414449712050552538645200530028313850555120733716592511635569409114700453525789025581300377880725972775085600396008957964323311428117244691582336527158365066145677372466540337591387648246179754880246786061678015765736034784172748111990155451812504916428470073086820438344449059265813729610744407769416281209846806417567508143127168469391220375848133604064941495318138995186356850499537172257558698660211209867413056396613653235821034062407994170649310823845649686668340028105050974546890501175528668541447336543563103466430662008066012993208881945280788171774250343627663369410110559804770825400236463189984035143362815795094721169895598134512843899236423676102490747564156979496508577434550969709651028798252015384146276966270616033680995675014765394713235420010482645991054453373757542997857041364102011104052183408617466225774823779726243985198662987177401228846614519110111065276457124355443548705577540422621922350598802932079068079395641159683935487840850241635618547306547893493282179513845449689869007764222599497540041578654686068592139562462132991059485344599705415321522182586956042532029399236652734431887209362164520189746545549515667128143649081188964206158671694901986030719740039611101643066197081304167175608590438053898459428003031710546969621113051416353905166446851126999498392793837256304262464712265404587089193728556912756465267225781301294868717069178464815151481514566317179945476576784297416586958491444974220784444601781194340380994143359145688912682755392492938416627041291625588181647218547350506624354287212134895345351903243553316745008485803499739710010779986167796784111466926446827648658354367719897402263402986336513755843575778168817759744)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [87771913553172130672099966901521231539276883177444047162253644047318659732542813131897149868524810667,87771913553172130671877635234014610321902011830563856657011866555182227055582004606326490969858486708,87771913553172130671877635234014610321902011830563856657011866555182227174424248377722997360174412249,74556796699004270321144473087275194405631115147403482833014478964138526615999353188570532047433885632010247057885,15446875758269110259989018468803759922401521364865545273504766074538347342608206644588487966237224877850169118209273979058252372244541932,1179488932399405620818086648258944687490728066468094790742318512921844556154258094478276081225055160608728948760452613161898959963083565218686780470827933196081719009635631014262520445185183298047]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 166270974845943139868074126670558075563423270454120823472145674951750712823818918461910929284512763448375275454467839363885538823213534142200285878431254550518525057014589573707811679856593267759849242737633048919466086566314292280156484496491991160852585375026887230914748499530096478098232651252356491658241543091618033401308828772821660151034418951808764129275834452338661670391172515785644615323023058564332407186535570410238342960312269977944822462002284419370110140134269911665891273882592018092118517085447608478716922843992432863500129074691371871509282738220454354871079053612669250895910985614141013951333118616759536088803331248497564734262129523823647599581576400817896390913178952077254326137485464646750958497912542165413374698845562637618780478956462688225897503879118065989155867704335972840434237223620870214883236648113234685175201970100964365873934709887567610876277102215103768048162135446999256485488210844756293383976918977114951335864975086684508111007078168939297920565448925866325813835322912475088442037424612052257346821407856423486455824997802049971759147797795200654047987841478308512736418305302399251689823506106851066747446586566370034240057730602055150482045285123454978073336855054236628919728372374344646367159532480008780293361991424277489480376248174701272954471010016653510753410691218520396007381035890427029327927266293042532265863755243615681201213530375952939232407752463689959333812231759803565904654396657274277216031925300584280205205956838939979918716993825994315771188448572775143350564904085892440368896974963450194468957053404472408397146389688053758642154019052044807737720460695542617916961918521536119552292200347637501484556676399067339470026448569890075216111695666079771590846824933645432189134055288642999324714534870805019817923148059270610889681509414108698469209757290330601284909540772761319246195256022297356050134831681592696784349705329449026364906980026864492123208559567197119062388370146712992445762511492712079963574082416216244269597774884285629492650904725148560910117360561248952798842694378164178903717733526127924665453281204586126683329658600802971594331297257150681971978471013513324156350419774901713842353999787593977966948771616514322372590254133362312253216987614129993831209166474499836568529275789148246626200985390925698665914506431539305047393621844073789665228358509078623811689438257944407666046059193236585793008781702278598390043585239485078674601917328425670615885737848600324420948868986681372701075936073578183313707032740544162551468479121108840656198934346350661271902702567089577263961116906748492753722734589679529958048808660349025060261742090651448344447262444210342998695467950703064323457991395406518087001290702103424372182108464628080)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [679722789401933321092136957481394060329396923681696379569709142929940419155391889613582783325277534874937071797121703,1307903432148279706714714098483541761665076193668899784341631331371996208672955696621331526566,38182514099434170886291176187973707814943338585855683527302917167381293503130578333847253314422519390477446394791,666177898613166970315933623850439992338984186931720483085126502599945049499110904549998134746267409678425182714803119,49455573578797576611218735047601296580624448877727177919087907650863820348390885968099545071381291130453108044738,89959164277955142596398362191526970539558967177931699337653321863542602770766608198460547405560525797,171958921685593581843366526203516302634606299855448138267432631422465363136159572029998278882452107521899888847295326747780822003,5138005863614841830040915593902010141524245016816504691124974860254196098944588625233788497893386330042381301,152988695052607745270856831827802926201602566679385904666625067500176558916060508043463467341267100737450737612039648982529097509950523090914439147193318706656413007725560204473343]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6926217412075766152363434141840838598954219114869010157201193354857052180261496230981004122874795628537435931773414655504205690192294299033846050234274384382921386836970858006047700384049003970483173191131441273972042664114777904611749955924682048315117915638231685680426304460661889369475920050799492378023375501740405806442975226155938417222843226496865217840024283551015497306590339851315148681139274486107984603675502356544815998464363487500770207002577355941847203166047852113386898022218604841726085201457859279308371495944626124255162466723390940037573056343045010952047475728855159885872920029897837513954908459080919064608600590133264892612833496225344268256010023491125163354519507168910238889838425040126598096513407791982203052712764008592356346371315090599035468333904193419777583999808323566867194958573186040017826813563780822303344465889235807903359024758821234030168277772515190935175442755150801164426418955207660527866377783910362788726734467013714113012783372969427912233670178512796150038335560596957162074099121930234469751550223078785996965921714976509325224131904086664366248834044816714796149118304348842353470646420947059668610753927664206775818427724161144367643499745115938286171683834681877399893176988165744394519763779929446017361892030180015326790045089251691889649060903465506593658729070784131835034112315525458968574672211251817972007661182311626435855946307420753108958750327835339657668618445391435376064562886738480405084125249454390109511390221779945842140268279203315952935167087123576174260928527705209651908532004871033198415954405060043304448883690284477587177061538225101458371239714923440048128309645611987199603861470148386184510679872861353669375757732876347180165555502000494860614620324375679803026277765416029033144710832377613881309623900377970228424720735563810365566368042593126864485695349282662528394998288451840123870463910926139506307569352141862870946448584431377908295714009346819211970010656736067916700384134067779302709249700612448165618642766928769282131880586399448290438891272169746582116821271925962985700671568726297002571276628672783185875710356140079767577590011678406259688624825090806091428481107813206585446916068181609934782385709229530255762515097859697996291797802519585174487442702529792588669669270093125722101566270490220945881748562053499835332708648066995780892610234336467682512609812526035314463773614703371871752599112213233545724805610084619844569655809894543074368554812921034868546441927178692933112040992153309042228598375496340961619962043568768848773639087109851820291389927282173330869751161924483355358384004036010934596793939555178247258899519052370380583797971868424584523086368245691443943800690525232501755478588473045201506226145688237767090756175070025636059797408692)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [76360514105272211387537064121321386139931260776343808538320241857841270894850628114257020021915153293879309087831,20991059121181031444031234838190355777533985755820791525028947872923759483840765168094152575225758591410913336354474196841648,679722789438633780624713182058600051749031564022577446805469061194346448750867633393608801925624676798389863546205498,9101171472046152681887956701204631575579556214138638292483690088572912754728006042964690240507860453712573755,75759250501384472633430338374173813754803900620409396863031772068870765446355458406446856917499782904812281115964,568963797081644032676788425335394139939441079554973967742367945989381413149669126704700939405923138516287,4912447133983029388669789582706,40242836255903469112285819234071923,1340496007769631484095009229498091812241899687967554764351809578561666309469169083920265885141,4660951425692827915688250780347548794383901323714346621139840960549952483567769300507498574812995694113174999,8478221253777206549572564800832459008175814998026377753940674746787847955739750062259953803048408,6477409055353043592821634996758428916385056135453267049295538751222545773365722114741330636562015297474770398,69453588510942875082615774577074479973076303656613031344709427011162467505492464633612325132936787450,1257883703143131689168459118079]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1084670719799208990416514497949513645142507571789152468141241576676467791719329920199879327217653974502246326797849574990799921384395462890862554854790533329797308626089100778795682028969931608282733064672553649040023975416626440281287135368816547338158339855463144861540908528587732331629993430035571240758048219321008028099103942655759402627336962857688863334888892986855966760032289862215147747969584260595691135820015463722878730743100576457623659543383589895112113838161311420235416848806687599449470899076807810922611579711055611321831666185178455247108571912310922504408085187560048550789579646061684747923408411335901811137793168770078818168192359374508583479768863765667945849427464372078569708745797092685389133707856266364807036671922479816476492977544102975443379919142651561031457292046992043026406052039359348279012365942307017106488264486729621524555671017811216703752408239518180166408456886129557663801166363578064040290348977856463364736898705402343499866172084645840686932167957396784512686833235425145506377306942499106276892618502080380107387888137596045454143734367502064416167833299846573400250168926652859675006316746588254190918515732548966548559316790966276545881750385629394817793867272656184833392263790781688139584995093143254266909122550159367029234665654969527699302968424890540280252130804742563418760695311368691679504514541098891540800553282145906323281394470446739819289762359865104022939710823437248846581855028193107834229480363571792623415321645555082247594115444355982574300331956810793697939372283722555226897019020593369750264246825790856542032709535128641661308729575868333824864877276475828502207276811982496949732542503807267704553905838225941010447374979099815867321769647414655618480268909501204328008726618301975577818071152808525215624119456452726783288427737417914490335652607873472862706687788972194904499024459208807112429588652746114977676767680328651464880495311252109753236554012024758280566613147583107609007934961377053175645995710663620238848186294743630795226743953133197424582065876059785823133049953774575263592407447168333815174358252002803711540518124792653245996620106839766957476536104696459731080924802805926068538891783250641914918024471821940860546440117518446102814797489647963360472221482570483030501392824587847717602762320972524729639407459479616062641469938066844132510210088503775485364140555350710760750714895434264649450522723663575980759645647519758745579513048885208886279964536549948421601209032322865438428414938253145112450514923020606350263046383350173340835550878607508189382930811217659655177472762529766776061952774397204010212663839361099735420243664992106584815749646999108002976312539107863592420170382683934730707548557764956548956570560610078661666570805566164483437394800201769678552459899555324523762915596438021969735130291916)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [568963797081644032676788425335394139939441079554973952775859492254632871204661024472233568662947908138531,4660951424872408718453743813009047020235349147025318687905512198883933430230902383871945028169478280820897333,312791155392479034898101878934806415675797129812512814685139637947212788067005169677427891592776242461638373018809923,60668532072385669860122312584584964294428614753948705675654724,38182514079275646285318150392607119724497876638344020309694774747463029909508640200890693199379743830554861221445,4660951425692827915688250780347548794494369706829104041710787933039920643250566391155081072140946508446021190,69453588584278660125559975473259485291248041724269974365800891775277739422493288467917007738869233223,69453588584285622650869712486249660642722097216031380751912054643321905918169792700875183206126696008,4660951425692827915688250780347548794383901323714346743745478214080268552187997442439535889087845322828396105,4660951425692827915688250780347548794383901323714346743745478214080268552187997422632495260521760924442408522,8478221253777206786749139335348355481165564931993667260081542868717335150998096080718392515999307,8478221253777206786707525228089476496312670642193710455833847836017923627737116275298690545071692,76360514105272211220663076940000574983445636996752682991043782889000915837461316755316234557102975170060069484109,1034939117892725436021257056358159008141656677587227577068716969837839019074557931858725811790,69453588600582905229457497493828146717390511057592704913093439079545907121119462888069066726878328399,8478221261734560716717504883190250623538199453914369729344787045481454293268052788713007121282640,1034939118864082118738383642360075170915779400888610224950201309453625332591451469091327555153,4660951425692827915688250780347548794383901323714346743745478214080268552187997442467341773487013525578692178,4660951425692827915688250780347548794383901323714346743745478214080246772122429099978215975146087333840926292,9321347339181299708061551873923422065904784380308274697550087484470812478081607292650224809390352840834266709,620620080775840645785035250079603911528168829230374259233268487636600427096611012734917558773262794028955630246671958,568963797081644032676788425335394139939441079554973952775859492254632871204740252634747833000541452088919,80569065710899267877436430643041764935889798059074719191731875206108406027253476998440644478920849784313231816280,9853439018090428857912763354643100891801982634546490681529457513498475295253838365300365963436371031800002137,9706655106667064281169670817343767327591002475239720689610251827777712231184175337583884776037322987860506202,9633263150955381992798124548694100545485512395586335693650648984917330699149343823725644182337798965890758235,9780047062378746569541217085993434109696492554893105685569854670638093763219006851442125369736847009830254172,9486479239532017416055032011394766981274532236279565701731443299196567635079680796009162994938750921951262301,9559871195243699704426578280044433763380022315932950697691046142056949167114512309867403588638274943921010270,568963797081644032676788425335394139939441079554973952775859492254632871123531386057626886967158902994527,74556796699004270321144473087275186994937403959166975724471438408112424006720334587574433522148509125569950103136,1191613656427102782891641909036989430440688480832490165599235171281122120859847114536758520713980896458337,38182514079275646285318150392607119723592919643867928123052972383250752084826416641860164600005687628506712880738,76360514105272211387537064121321675164224327911083212507153535455451793528848240080024932287807681515171233248867,69453588510942875082615774577074479973076303656613031344709410675614364150819283957515476899310188132,76360514105272211220663076940000567572751925808516175882500742332974813228182298154320136031817598663619772528229,568963797081644032676788425335394139939441079554973967742367946049275099764778468450708424316019087095398,4660951425692827915688250780347548794383901323714346743745478213946464080996813703590321579451955153792513639,44045416305794837099736430918634799546370424317330979496021652863621296510065155197357095306268938511583183546043692614792808,38182514079275646285318150392607119723592919643867928524762957529745783008756125923018747639875731061607514617449,4660951425692827915688250780347548794383901323714346743745478214080263107670126687617079846528042016151025258,9780047062378746569541217085993434109696492554893105685569854670638093763219006851442126402898639123076200043,568963797081644055556510980496109653304464802293642431093414958516760042753591207761972680864620141983340,568963797081644032676788425335394139952925989603162114466648917607412187896708510188694961347423901955693,620620080775840645785502497243711550115202689676115740829631229136986010413332610261963118027092455514326194616120942,38182514079275646285318150392607119723592919643867927520377577148825210739942648806959597209675222127998910183023,9706655106667064281169670817343767327591002475239720689610251827777712231184175337583884776163432574862079600,4660951425692827915688250780347548794383901323714346964424836098233008152088330450813581605891126401620358769,334955235183432348950657159001613324559244013798133214888611488183027040179882097325372858931005422134420264783558258,9101171472046419716934094388933787556307372629954766353365914096393684909548717063466071688604680221192468083,1034939118378414895681951374630209694209899674228008515187166429140672230156725397790025430644,679723090070432363236555606430180418702687720207317447470112682920945288772169239866386242676641779949391282463422069,4660951425692827915688250780347548794494369706829104041710787933039920643250404022934690632224175386100086390,674797538627384007362813172484080590240390112296770562113876875864655953478991731565922912177423576413846978278045303,69453588510942875082615774577074479973076303656613031344709410675614364150819283957425400508716267128,9321351819491236721272348259277371418019354296654163183544610709421298251664164353340539123512083028950234745,641552095899126890321203439780855819383678097916909421490053529591963977465219352438790083405994528528137217529460346,9321347339181199526630743106195938735514545747695591631354704197684451447805736923473645717937582472060581499,69453588510942875082615774577074479973076303656613031344709410675614364131012243328949392500924200572,38182514079275646285318150392607119723592919643867927520377583136232400216456311238439595150641483088082252183165,2582562669242246015759312309427081010416964720253914208691551827853429116371780279454071982688969561745645588374284777086,312791155337426094369326288016237524775673197722566067183849033405343120194033451150909268025215691187858831302571647,2562385144524194565073520951429017802962314835743261181926878865745180011389655377774638559554869194176981621763966350976,4660951425692827915688250780347548794383901323714346621139840960549952484897321894077862756624707336773154433,4660951425692827915688250780347548794494369706829104041725754441493655391793484865786604662943057057578858114,568963797081644032676788425335394139939441079554973967742367945989381414610002618166293008328023808784003,38182514079275646285318150392607119724497876638344020309817380384716024969572228912989518966754808642884851578500,1508504272357993564052315673671448660387706216421361117680169943679785304287191701781582206056114296506214890469196634939606752671365,2562385144524194565073520951429017802962314835743261222371737188463330599558332458025930493159396090287939523464348677766,4660951425692827915688250780347548794494369706829104041710787933039920643249998453975617882519949387831031431,69453588510942875082615774577074479973076303656613031344709410675614364220153598154511629272349783688,43715150584850501499391430274587651319128332552397200310980622368124705557079525287986042203586394569660671373691354144159369,312791155337426094369326288016237524775673197722566062246933161052015822573210101664891515281981996049095263059555978,2562385144524194565073520951429017802962314835743261181926879468567634951342967443830326447769269488914656738962718176907,44045416305794837099736430918634799546370424317330979496089056023106387311859609399589187277015631321684274487104772855936652,568963797081644032676788425335394139939441079554973952775859492254632871529179578130660295446103928714893,4660951425692827915688250780347548794383901323714346621139840960549952483567769300507498574722919303519254158,38182514079275646285318150392607119723592919643867928123028446460613173900816701766043257409201896012615746958992,334955235183432348950657159001613324559244013798133214888611831482987224681208932894364044813484139765459089658853009,625569380663140257376104611404965973906694123912843442796469895815408398777012236572716626292819369199652377962067602,1552866987463835815881689001187657474485797338993894358949042975315953446572847674652075800738976692557524429699857255626245769639571,568963797081644032676788425335394139939441079554973967742367945989381414610002618166293008328021392864918,1408686130622419089629659689210683353343928194769331094108704424038373510656561595209167357968838251487632662195815702440238819423895,69453588510942875082615774577074479973076303656613031344709410675614364131012243328859316110330279576,656327848222774820025808079818409674560583000143333963991538524971993163999243161340570338731851069153505506620454553,76360514105272211220663076940000574987968765482585346874777024490902787237979675531317819089894287045369176110746,9101171472046152661516103935996515669119691712139668634176178391406343907394550945282657761220206559246792347,82973973315665688142620597951247009608866150993791173281378414417521198163119167654327160717224728060761269712540,42723304368214339901832600302569257466713675682038285202314604939128855677449389027555725580685255729980767011873239754454685,536890516940003330119836377312875193790790839153991768353691107430733729512436973503078365925601904019396241360271006,568963797081644032676788425335394139939441079554973967742367945989381414610002618167030914135162641036960,3722383904491545510403096570307982572797067046598505268025998337394955683385866027424363383950586252623984310753654060706,9991675825642608384884401836752975220538160805,38483182627598191473482277526034111257124725613407871963782780829620372334861543216542794718614585481707120604887,40242836246231324289216501672097496,1633829188361797480517665408629042267433311136655449584443413803268697216635089569610675107711,2562385144524194567316546769955013808880463460737069745316198373771332695446991722634829575041410430520158460773077727111,671103901214971070908869566408275642331936423834371428828808505204512094973252512343663416445682277982974795376080779,1131140548388391700284615908016233006386463118450090645475876959791813545299400013657037148431643779905421,330047522103732358644610959,22150609870393824390177563850618770,611519768203051492358478615361156063085254911276476107019656623052175968109594844107866341593327895427057,154007107881350739676988028494750584865047707912152892348234974976068231469536747551873848843997363948817098030817767257661504906865582440374871693408997778305541259589759665021131783414069247]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 40351787947496532354677332466415141349782256291642232728972538397779371991668548752191699234052858033392771076163627360656911163988670650516305076110048700830697729947365359240564854637315583057984816781799542565639423521413447656903646974699775356981748163071330722704805284703186029590322454244794499685700001405419796598807352272630007094534956460844289050146490438119427078150918076462346291284818569722155997313289043690546910212969504116219198570868491794541041422168999845526060474406604525531411674178904181778578493440117398929387108338601359720854021024326221991709493738271886813210709378995629609666179482242448231971820903743849754876588501346929222487759213918427671316449515812720912262597728761331278413689924006646920009396543212211295005104652563295807177898322645031294321319480414683060271589561142946922788051729991087852035939640332364510225471523483801603044577498625577059548974047345179996482050924257879298621731255273100041384060041546296148809212201999956221747624099263522981374264636137949985441660230478742082185457499887733433970302349403292603581831242761964815888494117101497346065234337186941678913672449042759361673638365006517981116794876235771418477280340984118332571526026352588131403874282965115199050566243581344914608061162411679888702360890495176228987054094810108051256614555518727731316891004434582569826567238328680577282571722899782167221344109418469878368320449701186397786550464407850047401932114923330185695804421354711788681081170872170958808041375986975263097633143737914502957016751328703941987944182050704956909866782371500971894886106560511504814615855780960322586730866822617632164608314519346319609341993388064188879063991250536715763645904393107297238944516664714302849382620775199411043534868362998475033870743860857703028334332683545899025061783002994295815215737446769545885429949005232664140762836712618062744139452273537450393192903324869830916426447228158431429711454117302997238902410028839399161170976615379786345620027041515838552292722686954083055722524819370721819871254844536479526027092319923150624245722299903993671498431172498456791293071035219748687096518046160990345130595132704660108797656741968598880943122139165145750721293451962840227907846451288376135102270219141849575421081493705032573159283940857007570781903057160309187193822143654851411942670206375036032342278580191681005855705907278627969127694764054380373813249906353391732245476284573562413042096332143250192282867914407229452451821212186367120460986013131878298376383194736951957384749993610984507154855461679119780933044468550445216630982223562157562102443420258145043426080641487665686884387068603011650795938730523169074660427307149614532575438540825733135626497942069778871288729354149629577248006362443331148166273770298487679721001466543702860763096341936359506868140246996961369184175356779462243600280600289573983284179859342453159129524373838590512752105225343840765826487827319647847622239536560106565997648829012260244342206844906957548802591465769206798615293847791180990735173135055144072530494261408828482569114982768596319891559344226118142015210402861437502572273137183838335269014041887738814839034864074529762309394952315445564884520709558)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [82973973315665688609879999692552963640733871052138180928906402977663077535357222187967057987561807426209406105874,233962301564954213651421260540050716950,38182514079275646285318150392607216066229999176918211050994246938405122155795828534279171127589818257902187690327,38182514079275647453497180693509664497323212553043833720887852065606735586555702610306206492594463391998938298712,38182514079275646285318150392607216066229999176918211050994246938405122155795828534279165081632482553855188515161,4660951425692827915688250780347560554959716696401148809935821159473281513158427046835669234200177328066247002,38182514079275646285318150392607216066229999176918211050994246938405122155795828534279171127589818262301307943259,38182514079275646285318150392607216066229999176918211051116852574196660152810944760713068710619267923652219353436,568963797081644032676788425335395575556606042041155860587868793875571291841006848077928386054550045440349,568963797081644032676788425335395575556606042041155860587868793881015809711722051615682279565448917924190,38182514079275647453623477919417420755707037398418637147277720755152930613492649568576650706386745567504066787679,35534320707622039817367000723184310631326839781779309105267253395932834215401862745319374630476247428220729054702103620073824,4660951425692827915688250780347560554959716696401148809935821159428680022761609229092803207334778016805009761,4660951425692827915688250780347560554959716696401148809935821159428680022761528099454389338558889369316473186,38182514079275646285318150392607216066229999176918211050994246938405122155807128351595764483639187563926865951075,4660951425692827915688250780347560554959716696401148809977726065927877163830663387007896356105323621835192676,4660951425692827915688250780347560554959716696401148809950787667748610296792059035441546292062504996476926309,171958756270280441658357497611125718284447416916900787429051825431312840931362847836129135462366021234071706193091864644810815846,38182514079275646285318150392607216066229999176918211051337546898589623482642697342781646962356818602751741245799,4660951425692827915688250780347560554959716696401148809935821159428680022761609229092803207334778018684057960,38182514079275646285318150392607216066229999176918211050994246938405122155795828534279171127589818257901919254889,233962301891770384022761670716879845847,8478221253777206675547119560238964002285391975566228977426302175260916984670738392962483431258602,627197981398296121831166454333741472354033815529358482803341657729539993622222000379363310163843975592429,4660951429520617016235960968141237391646976079494480604340233223727967965181105313966203086816207767244749296,4660951425692827915688250780347548794383901323714346964439802606686742900631654573637178230191792283956918770,346037049426168296229110639029778715941922690467951621763971945702971149428115681827171216401705394490012900815649271,9559871195244133589040829786514037351636349842108861104908436261120890044204754794630336156249735888992582137,2024938602208782467452010700510040776038106011254985596363530414283251894312662293600996506106,5497979905112209590886608269749935404334837405564871987973574179352875430065467939169521259138171448305590987193894156799]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 77529449904527441699067815273336063879561446182082555807432308786025395297603377733990378111480044451452444664579510156811679647001136487972778746855349401482242005895183657413227335427150862785222250379905548804893145212780024378929920958224381921785343642358063137990918828327883411675145620279007965831790105157150626835313733548100605849357870439608020858286409018777204582532488849419489451734969454101669712687417561838618923627726723913508025169716329048456694034957268089819695212616983539777458925978520258226984693520573625515839503008093322863458908753826061497873385017409617124261763800751119468733343336573730732983598354425982939023567704404434502308424924482160573587164531664788443151787094368980712382512320461182977907940168821823101378458332949329274664155904690103663546494063013360711509395039623874743086900691359549785585993530887405681784553881048087577473630518986724878275041572238205040054321125069171755505923866054170092280558414348260583825209215300432016563925468167059171333784010954850262787456354797619394679734513169443604586739545840964029632622838328405526796600678368061735576070222444407196248598764110774363346345615773156163401054781618153118978262819756758780425911094934218918320214151659454325060635771798453539509301520303909367857548287922780374661097458509720127905968407529708674964812843045372763989060440146304554607198369126533444554017750025910122970622882298778745815320229623616345813275981641899764594566559634742369518745711585481497380009689880728694660301992754243797160065435767151933775964997071674279946439266135315039283065768796656375601443095010313622434493866046159982880650946187859402310142983451532152143144229616247391880341024751836144828788444874239717966796406888594680011201096767935524222599929827179453291312569456927080705635960476051739044139382676090764629701788062854754594605249601105103864698822918340412689595780482747837920573444651413585685369386173306282691787915832162273377408949974219592201307333007052172360753436256330636288004983965798912014263895318085179074169851820937379802486692543102017416366734867659342184440564316948874295234000102296636611796150892409892012496205683697686591557277613956638466545195001930358021221648732367998003549733451466958072446374538033284995551076205347267845327985021953821387573950608191264047156201885016204190248299814282484685900866956277944340122804483795365744320759190854841088590938546831355320304213100859121699242043338394896535804701031819458584624246214950694518199473397606590594502322841392241377592894581562078699291858560602228458727661198135467023723115423238670025076763338255581006213200746061947679349085290682951284038435833555527404452721250335379541349888202241160728314119046220776418173978609904205219336902748091209116248120460423991301352516969728361193932318868142309376791231897301535784112468043551615328967023151640393393537484323297134745239825100425977248919424624693011123180216257617300)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [38182514079275646285318150392607216066229999176918211051337546898589623482642697342781646962356818602754157165100,4660951425692827915688250780347560554959716696401148809935821159473281513160049768365443555366121910944512578,38182514079275646285318150392607216066229999176918211050994246936943486577878793497359882934192144840979285916227,2562385144524194643477164320275987069293431952985417330886926244088865143746501891936326840480439277102633818160755751493,4660951425692827915688250780347560554959716696401148809977726065927898943898259990253548060309976451242900176,4660951425692827923842362928795078951748819389159494370627518178017379011253396489884259736450411620064148187,4660951428153585313268460737810454111953272576892216347165660934690451633722647656671643906090740484027825087,4660951429520617016257348295983881694392230782330210334475582853969296496763300127319672647642563292434643905,42090544034732784271695180545245267079366615177760806429695794055202374442554070666991927653923614999203761208259,69453588510942877268207212083639693528459352173625239580088037206280772700308806304808544044698418116,568963797081644032676788425335394139939441079554973964749212592735692237398788375072797429056131616062405,312791155337426094369326288016238314014556153257313984929744870919415856960448009667955736875439987949934333330045894,53062934981452133112394833893445049671265804046260476865640257474200855007889521314854329374377254379769229851594,34239074626770975269766216907078603,4660951425692827915688250780347560554959716696401148809935821159473281513158427046835669234326286914799385550,568963797081644055556510728521667301930316207524778475957082771624015839229174048428607703017847355718607,21156353386435034795653251885377477114638419157932433515733438628215320294989491574680339015651706247708694883017825804467155,233962301555014424234258105368425577429,38182514110635902467477313016208920092192164407261610103102722369702053852540913484282943607689563082556769942486,38483182627596004523163280927345497565108731592073570387640265063827769958240913331861901454422695363278492777431,573444107586085864750929235593146295723849829706478654300806487727090725076655801645178993756431055961048,573444107586085859280191383896864556324742206955388174688477665974278987928767972686641457429960108129241,573444107586085861766989817134426442791556340825553613698069582943004420433871940286222011681230802762714,568963797548923816219388638523617525049103021808810782614701045951637298703722740013287667624176383015899,38182514128554680623901168477435702077141075396353172458742020288532834260770378343391134807518576417404327410652,4660951431708335020801022794472413302373978452326953432215254260343475244623996668159928912871792575168756701,4660951431708335000429170029271708089625302186835092316948298589279515676309142566576421718960645120999930846,568963797548903444366623437834688038921835119929135185425876719033935075443226860824142479227834998045663,4660951431708335020801022794472397923737126621269748739193807793980713482204158262772517422411416524206226400,568963797815958862357076375106575226602752935026854375161581706374937229609345044238069863701496943721441,568963797548923816219388645950594498786337118898793492937573885602782408898324542856621766881729463827426,4660951431708335020801022794479808617448314857776857282234363820083322761222759258871042707787922964503182307,38483182627598191940749828904732970748623020522041233349984180831041800372735150654271989144445258333202625444836,38483182627596004523142909074580163480977241768865580514508133703522914776495074503968982694101113778330721696741,568963797081644033672163443456430536102162322872659838606787049874289987544789090113814064831345811635174,4660951425692827915688250780347560554959716696401148809977726065927877163830663387007896356105334618025212903,38182514079275646285318150392607216066229999176918211050994246938405255976617188680170378036552859007033039502313,15991860620633974011174753433225310439133453867391330640395748579409783954446809300790270872081891327144683562089135599312108952376949746,9321347339181466525010233644915058287606051205342209087064759607307190870662234974773332928391647730960808947,343897017576068032823337093978623243533133603278537399101630867088158895498700455494350286146552624762083951736067332374519725050,568963797081644049586628514309119812961336952653287356054965360126340481498006441979018249744353518009340,69453588567981377486174890919666891557543805229152875822386154612448895976223160194076508724788313085,4660951429520617016235960968141237391646895191426152823229909302791300922570668929866528686523134952377269246,573444107586085859280191146752855221690657549406836054905332107285856535484230075317995913567286113451007]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3858131218506870522925429677522076266684021878346019825410797131161867511242592528837356192113267786658340147430247478208584377891393173480669575367753786977242295793180687837065529857472358827087102514390890199637604916371898054862966214248618854191745863383301461838861816337618592506809801618803572975910499540448532763799680897425599259847817311813877037790475678451413649474168402753980986527248542464839380925855015642441248212652865370447182860881330450210697567136176913287305689408830353359901359941797722883559905008223079865392367421624913304500864265086385923480434227077097014035638957916254808080387367831676764243719467307825600084109791743077962228631319291088509969867036176024743815682534731967661925054130770677044981282674245723167662575226208566106375774881145896995212706471172547428700222123019365904718641983225136754912216396027390340613566474443209220697626459446752836789813115926365518037010520172376400784861978574436558642136286573535938771041495625366179414425773228488493561998276328060391971892088746427157773361923618290175881231689221047624626426193949528408049000022626525047391750333829538429913619240031332951432484801941811456668197184775059785095286270882545754692325107007451747860728840438069109022792670698345353678945106227547166419220918810484967795513844773302726545569554810517836095277702850353574279103292694938654482553968673914678904925807984190526683912742861198221962523718833527163007573964965332767144468679944324119615975115620496472033587491884797675348651349352006888445206591289552257673151931359125757046094448070028499242551208832892952819513507486734535835283119150851716444752748713108383106452482430635681433228024404218022968536797256653268532465248759037037471204766115431470986484293523137003449700666745177307558098529414555582869514434630413320867674761531116359555908734685530470679180836016315054419115916901126353782745486083899221105976758098975806969368568061565860652594255536876455302789482391549791551955913970121247124757290017010095726408898611810212008045166391949798307255171158076020264648198953366115431086374833127457777980006290187893309879019365224359399954307079416071833043345924269900400333207770873678685855456080497913094750576002976060202757660581020749579001430629860986420279983077907228878221749516036174153379038686661977096819749148546904594300744324907862381318510451693296587997431457285866910953982186143647731910670735901379787588869830175757294748091476309162894669738356204938422927713795601137896158521822182596358989547696328705493548962675782083440531326329217926888693187302312515329946572999590284648767425981564413131620264973491430144933029541992939885224766460950714870649993465181105203864005587052098422482949650933746520332875890871205604066870576182878005395814216967380607811444464891637142628888992364443001855439308776626417069973672085566314416402664672706496997054285439690898737576130876879276626147768047462679949840210096728959815153651000323433383825744281996901)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [851458822714672380991762360096845143568969934216983077731916868726708768475574570159812965838851726134221730987585063367265760551729930835147353471859145732,568963797548903444366684146235759516344784923038548598401399019088830035584472242688317142670664295103493,38182514079275646285318150392607216066229999176918211050994246938405122155795828534279167500812485527998369479697,568963797815901823855887206386779883842136798584807555638541236192439779370495673364608012291525010635847,568963797081644032676788425335395575556606042041155860592984138907211567850422776734362348157388137282635,29089025011916815364135231418644194537107311239309967463552087198608947276266806716726092756121690410373842716627667809057895,38182514128554680623901168477374756530249686728802284537841331687234668533203794757209913651100833754782942477506,8478221253777206482869083069344814817463272921109550309585047691472729410235720179369647452306640,238297292897622551462995737387186189076643928254835817713186132169247039954334704401683414639164948359874259574156783215320349907,69453588510942875082615774577074479973076303656613032075549546658729722211336257545334862365855956208,4660951429520617016251379202741764414847673302462287678674929762294170714279295128687965891686142794692410646,14117646546336618962276617950444825,312791155502564727900096654776389987916830073436312265358345437388398735553876662258571832475303622195337592708382028,4660951425692827915688250780347560554959716696401148809935821159294859201401219909345688834866355044373085535,568963797782584064920811947558872928199132357637031733567925288239631091445691567166447508658940119465347,568963797081644032676788425335395575556606042041155860587868793859235742358547352215049906584502082321798,69453588596506843862403802192245230493055336885948077609085205335815961532683517718966846032797875608,568963797081644033672163443456430535980822816012251520148570505792441358953787376980136118223071791398297,4660951431708335020801022794220420766183444797941458643762876792965155903198923676634170969114282141600038298,21156353386435786329279739512143880563338047608077762806607719520492687077212816722471187995513305858485627018839758599208349,4660951429520617016254361927888399497406765654367587372192702181938694376453997652341663832627828329061400000,20991059115024467975855800285577038071961491147881958723218229668356289175946955573224277344937024696750248591867506086493637,38182514110632894597074256945492535048420115929078119272201058123409987450400544753430779351277471119446248635902,82522998080126474767861331733683104207782592149899531749283693804460382026084692167580521673216495605468187147775]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 83960450929684463913774146754548549265212196503161612629535911965337847601062676156685690440308226738641064322086224178996306254970668526598135026543883139548825614225620946106659116321934983625361041706471709343886419583991421499393633950316331938071858079823296503488464709082999587225873014957233792632065019718957682836227262574375104218390002553493188043003391103400466330459300347560133801684081969117130047703940364251931117676581128701969936708930668944463751883271747399625737862579613661523355115632372442982890603457800477740279099034232064545000328717671450519170246011791749007689095574061454137673496035058088334477672565529919008565832524354154113589521375772713888438316618652446176285363017492970147961809502103810804448263337390046783125440816364047225325587910535276767791577225728651441288208073916402818205694360828535913335842805807729634213764420437898316607460521616077670674980312957181797784536358554954404494692386596131191897233914079452697106266543164195567100867845362133084870165647178387234321143761316956007431026609925554104091080066863236471980139982431701320489624318922351243611545536688613974035689029030866105411943802353984419185147833159861602629235152513746820099685141383930900978082912819047187174342590521502901075641284248439226106413080748207101148862818078983458421247820170568496025156793983928073215583969846023219945634806382710626583244530518817035169170785655415044079892807853415774239212165158757233242206031118837738927828001705300150118563039827230829985991182373698971330548898433096507676280504441785189055290206834479922136506957419041590435691383078438689197790185569964378370993491310181394896562109670307799966156676380265285525065112177345070426814056466510508586249182309692999387023894594281491304596897909351847122871963025340059660845282017597610084235965171774581707628978402818746803071779176388620111079257830123511076031380564452233705488627186881367451325440721283472742129191852424577299361094013424610394984819909008514439399998088558713793025729076458979659215226446420246447532488469054969354709805506638316320290804272104657524634138086806282283638964594835292286143625345925638282284409104776496394452179149420546551534184478082655719095540979575623441992671045261350568671339252775793060679097517282543388804390669175108198737408338056310827166462324542342406221543345356447148192061318683438272181984864439027962328279049444091331707127844441658444907179139818421341655797062960463268113912709339275739803313226946333466428371547839486221399193786876614652881453190959542686760444652748193085449418799157683166399908174744762415412637829741093210050965266837794749692966767483310088190182141923967152175334933368241169034106936568390003867229278469393899818676039272172112666190939919840489826429264005071335060867504942531269796448447871035966467188314652686896314732092628251979694752370881561402949862)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4660951431708335020801022794242663703487983606586531983466260294150354235098559520656767503981685228687179432,8478221260739914243885265513902971303848423171878582661197353692163170779265922726105225764126477,1723345525675856762933772140302,11539956782058857182246172174013918030593459771550360322938506641722355799298553151917844711388183619009124203882122506986450606453014287,38182514128554680623901168475432072805780364307310681853981483805437210930522525982714381820080296613965671284496,2562385144524194565073520951429024268407244007483916164564217443796430423850576065691763430358573303643365349628934471444,65538393181151383227066100141835406728276196655895637849337039057836950783445134136450612242182324828827428175638,4660951425692827915688250780347548794383901323714346621139840960549952473597342288498324886440595413501329175,454392566466253114062877999305173653905891973461731600100829875170282676194563724050825608392405548416013709808353050,676028851321010136114485966797023100779829607018347406005142543903177780428759428038664119694487785597727360279494427,4674732419752592854428772777759,568904646974549207287649300450161147392079137452675396822954488685960296960235218711586254486688477815204109776699168,568963797215155470004466949145874020119475080075251904880156665903653113494631828365550882740105763733282,4660951427880178972670586372146925958074628660802788277015808487737804543572951229142011478040299606942793508,69446368038885401280230627495750292630490169318899467620760753164086613318966475121485221641696943723963400437541,4660951431708335020801022794368645496578183627207377215155712737894711978414776454331697355382294713735429927,568963797548903444365773386800041904454534297315950343905440543883333572372086674880231435830547882032936,38483182627596004523142909072637479756507919347373977830648285821725457173813805729473450863080576637513450503977,568963797081644032676788425335394692133073652848991068939118422410868860228313491332720958398557621174060,82973973315665688142620597951246987365928846454982528208038711034020012964787268018483138120689860657674182573869,4660951431434461400429053573749733426649232595631236476523258482648427788498878996681547230265529973493317434,69453588567981377485908095089893140921126282624029349160528721446200695053459418357290397048594612027,69453588510942875629080334268180789940163368291281162100557266756037889355082934766642471902069768156,38483182627598191473482277028771509129711652327321661449142636314322957687730228748781012237478362776101202280414,4660951425692827993102084175949317133083678875156949636238300213628277736371274160128818671684981742605811683,15578148459308954308956952320294884,69453588510942876236231070188292792830185751011243687764078432542091112251692561910284043223572791277,568963797081644037153426098324937031189818313042175279927765709095740544515452692249257227393371138539518,233962301555033768375429410958894481407]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1355921831539588930800956157617157366283056177725171978116164915834958075854872455760406926375393213653960523875906037428347333486830415032222765800155678315512224291189536238883901643808877448141841051189045401239169245311802603473414664006733153547164894967018177294356813761437105025801941484560413578355672798569264344354594163212869933282565247920359634403424890003131167577557705714718298954609522090420871507003506738762410465025300412204005787392231961944747515346541115893550093888466314918199775355809817152491282857787447474806896164637873809645614084293905595558112455010371998196331498462339631579037709416597522883626201236510469337349315160817297119434987972745478128752911802018268841196356559635262979780775932537079435349038943887854546608139292489046573064594588814285797521534310770965451544965872918596773976286544502642168809670608511710513262920617294814760793925425769068825842607945575246672695925169234096813565646757809257220416647258679283682310407923646491144501352908957080910603932636012062150707299173503768593765177647193511898909831544576460604370540780473202088482483587325954592089556241308661107835046524957066146532664101311102593653861337350121532317631733666085851854636277429763564920633956362642149004276167815528904889920423216188335964621829337254907017666193464762176075594374014996295830052359796084390024550356225447810398497010810383049158998036530479073514683646512940235720052355331264736936668485071078903798494098990275575148321019136195975398617851373379109127200929621420284402911699576462419249614984978964213131203273490477133799536744749390584925359688279816647863052533841320305591987913628903788253628885474305861850030004426949105048625902205677563021226546008763980680106411380180491025965459126753496092752395345467338212177826929348003424082343390477385003472080486145250518351196907293384667660271629946641944017237701926103351469910251080990684125083843707681054935945459809105733609944050299978705434001099826595667472459274762048275682437388247960087695926709670111683482134332070098248790505152434720360946237297885048290994531594104511225783499898849266107965069117862144668882195711983580252413896375320077638322185557439687481212157720927105274211146791519064970303494632256373514399781852285872711911079457324927024090043848072157604115311250644917953543655371020325371548400683569774658952123176005518055199600943462503826292494510039418927987567196093768294423289915669748276850598185607469139011470061564382027451540275339517764110564408254354360022369745087644719344945230220452175320875066615923689828435119604272644361297090568303778643157335410712047554750564576847240591230811202268553378151260075772576580709432208687962336735365940068175954844361485155583999114981031271450508078765043963293311704831678999834496287808893320267527071759358103137637935435530408421109108371324135220104782309061343709755577650863108720754353643954782221)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [8478221253777206497690470491721287834492598668369282482978181977055406415413921498766881576828996,6770976878199772746307820071357096044807016454066807033133955238232121896759242899605884196653251887812952346,1408686130622419089629659689210683353343928194769331094119561257863224407585786686505376381152379889310290004688460994997140202832160,4660951425692827915688250780347560554959716696401148809977727892894241147783532390476275263959572583343571233,568963797815901823855887206384969307231620368509632733648230961000945921995543908773941174521777212211491,69453588510942876236231070188292792830182938771577540084110257965842731566898941389553034420138656036,38182514079275646285318150392607119723592919643867928123028446461344058578393206204250963530960879367410178703654,4660951428153585313245085817153892677654090472863707930026165996976826672732157681082303360447608740938629416,20989420295459066308727136987042986606463843098624198975767303855355915017207068869944582448428174965675365020675439666511924169961226543,8478221260242591007475478871747589055701602331778126510470786037974009930344143427890939812757943,568963797548903444364559114976404610425866507256048428327801255725919193072416010714433135629873713365503]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 40975369063912972412828669674664561415258788098619167356320354264761675182528928134212328147850508551830264599235600070025505293150409034067005044901298412275436938443262281159823275806743691413107741103744261033651578295140301295126575966492354115021182610681278191544140759796374998608665260269157599524712439678860864817718329371156719291696393127196950915246090032775905564616095155702905951913546692276412593924165087328379643069801870298165095204389052509302668983988241238196504340037877558486393463456226273546168607060473705749710918600470416332481557428147163887032860461186391904074225726015124439219237569624591232428667836621207880186710571260994148884089752513528400684570493905971590541688959146953747672068153454775992960259219266128535290972720159453000687320749747415635978335672388039171959164336356298922437755812258790707966929407766875908444661133198781955216024908641836468817992492320795777302151668037469073026616783411496316745815335544215803260123130983444558891682187300991006974310058022908525784645981247459357570201758428209529754510920247722834457583781784274562188071901194411755265736410639208800259139904837222518221535106629703945900071472556602685201766038446579660207502750089223086297262887571151095794190970170558871878587803187769582921482195084122530728390338306370283472841152396540721950729251275558483718306166455720569064219205208258753586500426515934029136180696737099238390940034403673257073208598756669230462437539805253733256681854843728522877210175810985702404997168592499398516393375286280774325924419558655868685068980405463062603136477701199498960997733126563576364801991460068587571734221989628006115116180059759872448848226134570300127822737415772852653624165647281954498408260880519702933422121199787568349475328841417650807769110762407681433684670617586801110556866935666149526543359173780467884552440995747443479820277280274952620863734283903767246242589237101522175122001506450277015625085535485714300632013597947301743479080550863172764842338140035635928722278112507796313943384254979681604934445289417106742861678120174688164431501972320827177797915962577048067159521599816245987811360961903514885760169469629432372062700679039826902755349078511486537652089921011352798232448127180234599183778830839123743683775636685601920340914173223469220227898846544349951192614237993475135665188120164207897031985483170128018258078690308517526320304862255206510854964157485003544210479900059298412705800641104586786787912141222783692173223308026723971684924611138172908015357449322684315955978354347446825050727469190485148299509843682576600343238675842464122961869660660780372971120102475826779130472927287170764591999706656971562995760658793294624767011244140085330053552277038107150587375490356828040202306634441028700993722061583496375841377445423301285601106416471479658110885430676)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [126335341539639330371966524720982270033484935368711433229162886483414224893531251590414992]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 145 s25 16896 (Replay.Compact.unpack 145 16896 350655829762447166895110017165467736676886409433169660281058631109588225238027546131890226396474185821439086698524994202023547527030210693726862677100591112465472413690468815729629865758491338964080994921137685596196677957635762341665120763920899142941234460163975075246607107856006470190727435733809689640113620553236604493829834102384617873736230508086230940173872589988358448865133907300620954630112391959160973575120930103881716489175427540320218962305023697860141219826708101139865282581823146629032507130489445528829352877330064988661866669449123929090560329154265068185988247175674461040390189703780774276595991861178690602598223491883706296485258621784983732584492590679840725006979028702715930701482870747761771267790962690534715729927525138502220288677956939089017584046529823025060051666637561326104345369296673373237)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235109661292407076190416386172207557492362162428717563912 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 17040
  rw [show get s26 17040 = 32566525340634699967235109661292407076190416386172207557492362162428717563912 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235109661292407076190416386172207557492362162428717563912)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235109661292407076190416386172207557492362162428717563912 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235109661292407076190416386172207557492362162428717563912 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b63,b65,b76,b77,b80,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b62 b63 b65 b76 b77 b80 b86 b112 b113 b125 b127
