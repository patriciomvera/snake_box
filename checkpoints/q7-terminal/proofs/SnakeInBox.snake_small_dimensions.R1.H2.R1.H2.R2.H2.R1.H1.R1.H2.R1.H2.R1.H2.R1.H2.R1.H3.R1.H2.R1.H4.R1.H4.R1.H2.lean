import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 48933166587913)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292879) (leaf 18143082831885)) (.fork (leaf 18143082831881) (.fork (leaf 79715733987337) (leaf 44532435656719)))) (.fork (.fork (leaf 79716807745551) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))))) (.fork (.fork (.fork (leaf 4227349) (leaf 47830433718279)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4276503) (leaf 18143619751945)))) (.fork (.fork (leaf 48930482233365) (leaf 31337759285257)) (.fork (leaf 84116465000473) (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4325661) (leaf 18144022454287)))) (.fork (.fork (leaf 34636831121435) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4292897) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958915513773156287776047110)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4358439) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225878454323)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4210995) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 100613300412471)) (.fork (leaf 100613300346919) (.fork (leaf 35737953558581) (leaf 66524279136309)))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 35738356244527)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 70927023349823) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 44535388905541) (.fork (leaf 48933972287557) (leaf 51132995575877)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4211015)))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 48933166964745) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4227401)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 51132458688581) (.fork (leaf 59929625468997) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 43435743043599) (leaf 61028197556239)) (.fork (leaf 61028197523471) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4391247) (leaf 44535523156041)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 53331750395977)))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 63227757764691))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4391251)))) (.fork (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 66528305946709) (leaf 4227413))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4342101)) (.fork (leaf 4391253) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526426767385) (leaf 52233044189211)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (leaf 51133398294605)) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)) (.fork (leaf 4243805) (.fork (leaf 4342109) (leaf 4391261)))) (.fork (.fork (leaf 69825364451415) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 881482221023039860632889884708) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4358501) (leaf 4391269)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66528037642343)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (leaf 70926621089897) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 58830516477995) (leaf 62129722712109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930564993069) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 70927023743087)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 65428794531939) (.fork (leaf 64329148555347) (leaf 67627952005219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428660183123) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4243829) (leaf 4325749)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 70927023808631)) (.fork (leaf 66528440393785) (.fork (leaf 66528440164409) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732002907)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 89619258433539)) (.fork (leaf 107211444477955) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4538757) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 92919001391241)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276))))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209782210711) (leaf 101717107744919)) (.fork (leaf 119311441272983) (.fork (leaf 135804115935383) (leaf 88520954929289)))) (.fork (.fork (leaf 88520954929177) (leaf 84122774085657)) (.fork (leaf 119307280490521) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 123709622067353)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 87421577519247) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127005875364007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128104984289417)))) (.fork (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 131403384938639) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 101717107974323)))) (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (.fork (leaf 105015642841239) (leaf 100617327796375)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 4407735) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 101717107875993))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716973658265) (leaf 103916399665325)) (.fork (leaf 139100906021037) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 105015911309487) (leaf 105015642808479))) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 1119166712108040133912984830020) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 127008023109831) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4587975)) (.fork (leaf 129207314800843) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 131405666967751)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 123709085573321) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)))) (.fork (.fork (leaf 4489681) (.fork (leaf 120410953392339) (leaf 133605092925651))) (.fork (leaf 121510330277973) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 123709890961621) (.fork (leaf 4473301) (leaf 122609976631383)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 123710025179351) (leaf 4407767))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493337) (leaf 123709622395033)))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4440541) (.fork (leaf 4522461) (leaf 123710025195735))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 122610245099727)))) (.fork (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 123710025212065))) (.fork (leaf 123710025113761) (.fork (leaf 123709890961617) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 125909316690019) (.fork (leaf 129208120270947) (leaf 133606166782051)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 132506789388457) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4555241) (leaf 4588009)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 139104127590573) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4456943) (leaf 4555247)))) (.fork (.fork (leaf 4588015) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588017) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599603)))) (.fork (.fork (leaf 133605898215603) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (leaf 134706483601589) (.fork (leaf 139104664461525) (leaf 139104664461493))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 135805995245751)) (.fork (leaf 135805189939383) (.fork (leaf 4497955) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (leaf 138004481663099) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224686305)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1138699) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 4 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1335331) (leaf 1368103)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 16 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 137998441078801) (leaf 96217535471641))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 22 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108256710681) (leaf 137998977949721)) (.fork (leaf 138000991215671) (.fork (leaf 138003138699351) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 16 1 (by decide)),(jointC h 4 1 16 0 (by decide))⟩⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 13087408144) (leaf 113259361976336)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13825064995)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 32 1 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) :=
  ⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))) (.fork (leaf 16913031292) (.fork (leaf 116562057658446) (leaf 117661569302606))))) :=
  ⟨⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 117661971955796) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350539) (.fork (leaf 3350667) (leaf 3481611))))) :=
  ⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 11 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3596427)))) (.fork (.fork (leaf 3842059) (.fork (leaf 3940491) (leaf 4071435))) (.fork (leaf 4071563) (.fork (leaf 4169867) (leaf 21543125008))))) :=
  ⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 41 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25703874576) (leaf 27448705040)))) (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 32280543248))))) (.fork (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236563) (.fork (leaf 2629779) (leaf 3088531)))) (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3842195)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071571) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971))))) :=
  ⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2744355) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (.fork (leaf 3350563) (leaf 3350691))) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915))))) :=
  ⟨⟨⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 11 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3842083) (.fork (leaf 3940515) (leaf 4071459)))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 19127451694) (leaf 20738064430))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 22482894894) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29327999022)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩,⟨(endpointC h 16 0 41 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 13 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 20335460404)))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (.fork (leaf 22482944052) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25301516340) (leaf 25569951796)) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 27448999988)))) (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 29462265908) (.fork (leaf 31609749556) (leaf 32280838196)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 26 1 (by decide)),⟨(endpointC h 25 0 42 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243)))) (.fork (.fork (leaf 2482371) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2793539) (.fork (leaf 2809923) (leaf 3022915)))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3088579) (.fork (leaf 3121347) (leaf 3137603)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 41 0 (by decide)),⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3137731) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723)))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971))))) :=
  ⟨⟨⟨(endpointC h 32 1 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580099) (leaf 3596483)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4169795) (leaf 4169923))) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974))))) :=
  ⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))))) (.fork (.fork (.fork (leaf 29462478926) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 20335722580)))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 22483206228) (.fork (leaf 24764907604) (leaf 26912391252)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 38 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449262164) (leaf 28523003988)) (.fork (leaf 28925657172) (.fork (leaf 29328310356) (leaf 33354842196)))) (.fork (.fork (leaf 18322473046) (leaf 20335738966)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 24764923990))))) :=
  ⟨⟨⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 22 1 (by decide)),⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 22 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 18322686064)))) (.fork (.fork (leaf 20335951984) (.fork (leaf 21543911536) (leaf 22080782448))) (.fork (leaf 25302007920) (.fork (leaf 26912620656) (leaf 27449491568))))) :=
  ⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 31610241136) (.fork (leaf 33355071600) (leaf 17517445240)))) (.fork (.fork (leaf 18322751608) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22349283448))))) (.fork (.fork (.fork (leaf 22483501176) (leaf 22886154360)) (.fork (leaf 23020372088) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (leaf 27449557112) (leaf 28523298936)) (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 32281395320)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 42 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 59 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 41 0 (by decide))⟩,⟨(endpointC h 59 0 42 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 21544009852)))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 24765235324))))) :=
  ⟨⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28523331708)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 44535120011273) (leaf 48933166587913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 18143082831885)) (.fork (leaf 18143082831881) (.fork (leaf 79715733987337) (leaf 44532435656719)))) (.fork (.fork (leaf 79716807745551) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))))) (.fork (.fork (.fork (leaf 4227349) (leaf 47830433718279)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4276503) (leaf 18143619751945)))) (.fork (.fork (leaf 48930482233365) (leaf 31337759285257)) (.fork (leaf 84116465000473) (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232)))))) (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4325661) (leaf 18144022454287)))) (.fork (.fork (leaf 34636831121435) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4292897) (leaf 4342049)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958915513773156287776047110)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4358439) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797)))))) (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225878454323)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4210995) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 100613300412471)) (.fork (leaf 100613300346919) (.fork (leaf 35737953558581) (leaf 66524279136309)))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 35738356244527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 70927023349823) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 44535388905541) (.fork (leaf 48933972287557) (leaf 51132995575877)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4211015)))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 48933166964745) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 51132458688581) (.fork (leaf 59929625468997) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 43435743043599) (leaf 61028197556239)) (.fork (leaf 61028197523471) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4391247) (leaf 44535523156041)))))) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 53331750395977)))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4391251)))) (.fork (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 66528305946709) (leaf 4227413)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4342101)) (.fork (leaf 4391253) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526426767385) (leaf 52233044189211)))))) (.fork (.fork (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (leaf 51133398294605)) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)) (.fork (leaf 4243805) (.fork (leaf 4342109) (leaf 4391261)))) (.fork (.fork (leaf 69825364451415) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 881482221023039860632889884708) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4358501) (leaf 4391269)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (leaf 70926621089897) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 58830516477995) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 70927023743087)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 65428794531939) (.fork (leaf 64329148555347) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4243829) (leaf 4325749)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 70927023808631)) (.fork (leaf 66528440393785) (.fork (leaf 66528440164409) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))))) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732002907)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 89619258433539)) (.fork (leaf 107211444477955) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4538757) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 92919001391241)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))))) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276))))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 101717107744919)) (.fork (leaf 119311441272983) (.fork (leaf 135804115935383) (leaf 88520954929289)))) (.fork (.fork (leaf 88520954929177) (leaf 84122774085657)) (.fork (leaf 119307280490521) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 123709622067353)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 87421577519247) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128104984289417)))) (.fork (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 131403384938639) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 101717107974323)))) (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (.fork (leaf 105015642841239) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 4407735) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 103916399665325)) (.fork (leaf 139100906021037) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 105015911309487) (leaf 105015642808479))) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 1119166712108040133912984830020) (leaf 4424133)))) (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 127008023109831) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4587975)) (.fork (leaf 129207314800843) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 131405666967751)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 123709085573321) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)))) (.fork (.fork (leaf 4489681) (.fork (leaf 120410953392339) (leaf 133605092925651))) (.fork (leaf 121510330277973) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 123709890961621) (.fork (leaf 4473301) (leaf 122609976631383)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 123710025179351) (leaf 4407767))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493337) (leaf 123709622395033)))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4440541) (.fork (leaf 4522461) (leaf 123710025195735))))) (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 122610245099727)))) (.fork (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 123710025212065))) (.fork (leaf 123710025113761) (.fork (leaf 123709890961617) (leaf 1188499817268446144018875940960))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 125909316690019) (.fork (leaf 129208120270947) (leaf 133606166782051)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 132506789388457) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4555241) (leaf 4588009))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 139104127590573) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4456943) (leaf 4555247)))) (.fork (.fork (leaf 4588015) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599603)))) (.fork (.fork (leaf 133605898215603) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (leaf 134706483601589) (.fork (leaf 139104664461525) (leaf 139104664461493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 135805995245751)) (.fork (leaf 135805189939383) (.fork (leaf 4497955) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (leaf 138004481663099) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224686305)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1138699) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1335331) (leaf 1368103)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 137998441078801) (leaf 96217535471641))))) (.fork (.fork (.fork (leaf 117108256710681) (leaf 137998977949721)) (.fork (leaf 138000991215671) (.fork (leaf 138003138699351) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 13087408144) (leaf 113259361976336)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13825064995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))) (.fork (leaf 16913031292) (.fork (leaf 116562057658446) (leaf 117661569302606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 117661971955796) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307)))))) (.fork (.fork (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350539) (.fork (leaf 3350667) (leaf 3481611))))) (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (.fork (leaf 3580043) (leaf 3596427)))) (.fork (.fork (leaf 3842059) (.fork (leaf 3940491) (leaf 4071435))) (.fork (leaf 4071563) (.fork (leaf 4169867) (leaf 21543125008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23019520016) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25703874576) (leaf 27448705040)))) (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 32280543248))))) (.fork (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236563) (.fork (leaf 2629779) (leaf 3088531)))) (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3842195)))))) (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971))))) (.fork (.fork (.fork (leaf 2744355) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (.fork (leaf 3350563) (leaf 3350691))) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3842083) (.fork (leaf 3940515) (leaf 4071459)))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 19127451694) (leaf 20738064430))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 22482894894) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29327999022)))))) (.fork (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 20335460404)))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (.fork (leaf 22482944052) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 25301516340) (leaf 25569951796)) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 27448999988)))) (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 29462265908) (.fork (leaf 31609749556) (leaf 32280838196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2482243)))) (.fork (.fork (leaf 2482371) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2793539) (.fork (leaf 2809923) (leaf 3022915)))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3088579) (.fork (leaf 3121347) (leaf 3137603)))))) (.fork (.fork (.fork (.fork (leaf 3137731) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723)))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3596483)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4169795) (leaf 4169923))) (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))))) (.fork (.fork (.fork (leaf 29462478926) (leaf 33354793038)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 20335722580)))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 22483206228) (.fork (leaf 24764907604) (leaf 26912391252)))))) (.fork (.fork (.fork (.fork (leaf 27449262164) (leaf 28523003988)) (.fork (leaf 28925657172) (.fork (leaf 29328310356) (leaf 33354842196)))) (.fork (.fork (leaf 18322473046) (leaf 20335738966)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 24764923990))))) (.fork (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 18322686064)))) (.fork (.fork (leaf 20335951984) (.fork (leaf 21543911536) (leaf 22080782448))) (.fork (leaf 25302007920) (.fork (leaf 26912620656) (leaf 27449491568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 31610241136) (.fork (leaf 33355071600) (leaf 17517445240)))) (.fork (.fork (leaf 18322751608) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22349283448))))) (.fork (.fork (.fork (leaf 22483501176) (leaf 22886154360)) (.fork (leaf 23020372088) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (leaf 27449557112) (leaf 28523298936)) (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 32281395320)))))) (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 21544009852)))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 28523331708)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804))) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,37192959747954937597955,62721974620447916003340,249914984625695158228834904699001540631,1644360053834124907879560590187592116539417,26611551472501694385986224773140508,200727545178449032575217684647669960737,4476666847251496850742612987938,26611551468874179003327384360587299,180786690887054981592196098807461842980,43567507215594198805125342282715178,42512821916204311943080085215842347,180786690887057399296261342489443831857,2341300876828104719811335405163223560130613,32886730854116157514563312765433374896712696565817,4496476306026850073976747790394,40161567950068951842328705229721663,1644360053834124851059899494347431228936259,13470597561010530488816491844017154292746227780,22068687851214777970012097658523729,204715716399240931661029344854877540435,43567269502090665129625028923592790,4753999269073820604872522731610,3169205089899514502266808701019,139864739932,140940972125,145237708894,3644650234838908657026756776033,281815159004971260743622292214492958819,3644650234838908665822849798244,337644682622678749505226878858565652583,42269670743487100654289191162679402,29856974738307892383682901658996843,149531234412,146314006638,139865002095,133428187250,3347527697054309484932488564851,146311647350,281811264772426257750606996552715341944,142013272185,3644632100508856551023087980666,1287211731688800043706501192404475069912759643485245564,3288099320137791868688260272253,3288099321908733349556975439998,1484759985806680735895459857299617038740705919328587904,249914984625695158228834869514629451905,3268289863133344097525284802690,26854801702185222375792807223038086,47868906886961167018766050741913423851651367800969,212692057929625910616795628322530791585,212692057483959033993285395959386706261,220668398984603230484223859161219600804,25962752021863400093065534578921895,186099059659935641976475227023529480616,34401264525765547754731697400451499,209004190203027195483829063202642501465242642108880671530757198252,26936109646286007343011323707789742,220668399459944399538034935507264639409,43162096766047774152942870219264434,24989711368122979023220606944547252,24990355211791360284353322327609781,751328401830199965595201289394025873053751355124289974,220668398865760987745790957904384790968,43242750948432238402841872903016890,180786690857339584946068513693184037307,29858083935000943687662457752916413,271180037251692689122488069898568995262,30830530399284353119650688324735423,41216362200273177273388948142854594,1646049912067955126787361309307249329651809196215596433050338654558786585785410881271771042243,203917766575191524078450703714834530749647967614469754746332647625944324280927809126535620,191982008901356642016410476215884396369927711746992311302081307351509639232868815218151877,30507200271690417996945696361288135,265862476172014914599720371986606068168,329669314529127012267078777397937967561,37731538893015193642556585881183922575184771513505718317325665822020831139677565101201885482963799926637937824203,138792767948,265862475835286759219624245176182510030,265862476172013705378752852179152277967,319032975336058724851748547628803035600,38944454997077333360948870497735122,29856974723800044570451421764784596,25962752089563983969351706162401751,271180767438245461506337321580575330777,41216362196644038415075866221908442,562243743136751557030626921075340281554808982834515343580610245653898526984370913476821455895851477242332,4912455596463784758257670164958,68633269356605810248621324108089608651787233481035183262268175230539942284334913477692174550080688608,180786691213871151963536491380830638561,289791500822561956476607493682885169634,2341300881777161219535163002771723456516579,34887794776707811614253449079099877,244597423595537402833829644264231375334,25962752089563983807211123655053800,4536095224758220198756466627049,281815158995077412869076037362729095658,41657524977320113908159717963498964063937754141166,42594189297145527381072347183256048,281815565128544398711162796566763540978,35374632025900666463176820036080116,4575714140242945341170752360949,4912455596463820795857493037558,244587769029903480873579303445681705465,329669314529129430118844100839923421691,29856974723800339286011030179058172,244588337076025290608459886472533021181,212692057454238801643915383324452229631]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2988186790092387108996924326747867502900110178897954948252642870001700242253879588766436957818140872586290179732252862511556314408945437010595343896060472298894486604898890929015047330509173610636839634083754122266182595527761592013964113791961291848254891139644744369473345837306381257781927972598227948740123516205589364677589725265782093298549630166257069559038362544361668910284741994782185292721577396499991240919011534067045134111872687031917617003991539574421644676637811360255758786359465168702714658270965587681440734037002229581173572100897461485197521901549628488395514898668811080042282603804237557645348400106784502371776150788006540992508859445634858566200301829605380191409896171057314278297921240281814396185680990987504052446088545030471679920399655939019072390407278084116061263420772040769849096762443724950220573137032786288213699162079139053014113363322621108825625730469030247836845157707377618870804020694453732740392837239239845197474623906593035933898947695405285358058894493628177637502578956378010613460763727798100841721751528513522760045271495711556442430825149225573058003438442485836328407704589210295211054779748118201185351605008919382037930749478169250871108685622947389983349535635948939323540484493062828195664059854587000924871185151714067082834408191922741204947071297125357124481711928743810612071474270795731492623767561287407845165588406272194415727382739453477528865014090734976871602393013077910651756383666013266929294130511612118292046292289954439553150749945935623508572857046405513403660308572627085537412501620731003855364659739792275674481096543295154159889103406189383337202604485087799095188830950498827957587783633649638231235503531686656404006054665190112925145807856659852203740357064707372387641972829252958313826030845047420873695803230386642007429276269914438388078985951112175376541556563292973063100285544315953219707288837362983515889057213196372293328812079779217432914046037885928942426228485604502617524332934715917247018577518318615191989199793413303816978059860237482391597394639009280035958218384168848669445707562174163994377799760573076612961966715972347263642644877807560138524710451443350762543649620250766456819269107015429162704416539803311276736447442927539435534182615669021400806006789468440378224023130444182513339228768229541713701649217460017739705628320502001781065810054292702151484466322807930270744131497679602439047088089931446311255489072540999862859588168834255457338793454903705031987352759472215503940888698500135073083319741711958085555974532621664821723727188924052651664646327506118413114683096837210366165397633389560917959134451946286285639331369128493913871723293888376769817568085347422091263190189971329970462847528919693581949598069671187265981040803780419146290404245614366715317530829318875663439974061640592045337026141285203803397675911967146357472165216152549873887416291393923335689508255997191801573488947532789222463478721730326994164069863283150182080279581758228443894456951869548522279691675437245780694008567593959220453021924073539231140865760304495994643236447180887186920324492822644158650694178706946078864232289721722323036800295169348276776542676599902795742109901312892145189055954068149565397092475460929319507262012320956485853884001875563462059970256120845980070081911489444114591271398156666366164540873156773439734550)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [277024282327430157824980840648990760027105713533338770984400647400239913222012022434304512,44542568424457712653901311507501571,200727545010123037155373195676716569092,40242836246231324181125711494943238,1644360053834124851059899494347431228150279,41945152189828673927506035142103560,372204367044940739490769006057225261581,38032207401017683761234326332543471150413221287420949452361959190345459557430422285680797683410813436449168560658,34400779250852148744550678072136213,200727545010068633427437175704557556247,273045696436151864687737782663816193306302064326959989244876935585094637245911755430040089,2911758290802529200292499755547,2373977959347879584934389398718513078211102,26611551472501694331934218119287327,29856974723799453788243500499112481,1644360053834689409746400777396955475513890,2674044785497858175912212894243,904031575804392245143645056591249485087655456158093861,24502874109260193320881697697501735,148460835368,5031294213457524220588436394537,26936099741556029352577140663915057,265862475865002157194043504385235358261,24503517952928574582014416839184950,38944454997077333451023074685096503,180786690877146625427060612515202601529,249914984625695158228816855116388405827,10544838503802665154547823053070619421558557720623975764554,25962752096817538833002882751959629,42837340469862738669863241236419155,43486615319706200879726026239840854,272548373199742080695893453959095806683510916424503739753116676437200334868657414950097498,274537666145381227264514982951683090043912741027693130622878532344772972856707548452229723,45110475893359959425771834543510110,45434994447018386152554990564086367,138791064160,138792374881,138791195234,138790015587,138790802020,138791850597,138791981670,138792112743,138792243816,138793685610,41944676733798531495709248820712043,41944914447302065171209562179834476,139867361901,139865789039,139866051184,139866313329,139867099762,42269195287456958222492404841288307,145238495860,145239020149,145237971575,145238626936,145238758009,145239282298,269067110544873571550494724678641626585498415120581207505353223769949361269811488425775739,146312958589,140937761407,140937826944,140938285697,140939399810,42593713841115384949275560861864579,142011306628,142013141637,142014452359,42918232394773811676058716882440840,143086883466,143085048459,143085572749,143087014542,143087276687,143087538832,43242988661935772078342186262139537,144158790290,144160363156,147384472213,147385389718,147386438295,147384996504,147385914009,147384341147,147387093660,148457951901,148461097630,148458738335,275034989381791011256359311656403476666703888930149380114638791492667275233961888932172448,44867086978116139380684467528077985,149531955874,149531693731,149534315172,150605697702,150606615207,150605435560,150606221993,279013575273069304393602369641578043387507538136528161854162503307812551210062155936436906,279013575273069307043913423185004477604816846384869260079842708136811408329820348832027307,42269848960903835281478738002481836,42594367514562262008261894023058093,43243404621879115461828206064210606,43567923175537542188611362084786863,164834981778104946304777385899448242864,42837994143311386508185462827782833,115655492768076770837170861059892187826,42269611266746657269405941041074867,43163225779453746131677400647471796,43487744333112172858460556668048053,42919836864209926086590033632039606,41946301012693421259463800241984183,44217594224227918884573400583508664,44542112777886345611356556604084921,45191149885203199064922868645237434,43893095480028267547037878207058619,44461240662433752828473741698601660,44785759216092179555256897719177917,45435014256477161523720047385776831,25963197756440607443559670334100160,40242836246231619887554211526120129,200933827156732803562910316077545084186011864772411673956340167792820628147633164217750210,26936753373896771997326899487871683,36672854840490146402280107889758916,26936753365434291260024493385880261,37159692081219339868212979138925254,26936753373896771997313700248064711,32291636424574613711617968346075848,3169281252668908119266956415689,3169281252668872081673844429514,2852329912262680086762054226635,2733434475017242671953838478028,3763492480381300689683561190093,2614577723545570838075144278734,3644650234838872628229737812687,2674044787859293618926168249040,4753961791930654664802058638034,4753999269073784576075503768275,4912455596463784758257938600660,3941850147122770305940413682389,3307908780684068547398021354198,3307889435804919377075756274391,3307908780684086572792720855768,3248480404358026903089242706649,3248480404358026903088705835738,2753243933792595895187973280475,3347527697054273456135469601500,5031297842006212819711761978077,2911700261182596077374702555870,4575694797429831507103957062367,3288099321908733349558586053344,3288099321908679299764377228001,4753999269073820613670764810978,4753999269073820613670763238115,4575714142308998702820921643748,4575714142308998702819847901925,4753999269073820613668615754470,4912455596463820795851050586855,4912437462133768681051288769256,4892646137688395506226247963369,4833217762395335503453115126506,3446574990340905884941785371371,4892646137836059539611008307948,4714380351523042100809141457645,4734189810298395324043813130990,4595523598870706597417238139631,3684259480983130226464554357488,3169281252668908119269104423665,3644650234838908665829293298418,3644650234838908665829292249843,3307908780684086572791647113972,3307908780684086572792722690805,2674006099871630507778622296822,3248480404358026903089244672759,3248461060364195340917863092984,3248480403177309174984658391801,3248480404357900795702069695226,4496476307207441694694159094523,4476647504438383016675817689852,4476666848432160535651939324669,3644649025913053013600563106558,29856974740725743464459209144701696,25962722369331634563314672255537921,3307929330356966659838521578242,41216391921713714539212265485669123,34401264525766285732600836907078404,26936277996459205673996728802874117,26936278003712760627722096963097350,29856964829951874786206165306413831,68633269356599842369762166445618904856493155257471507668289018997196321677493700686759520815637009160,181245115454917082018488752111769658049384592708361,265862475865004575045682733644121641739,249914984625695158228618696735200088845,26611551472501989533895802172478222,26611551472501989515868194491077391,35374939035030261663501614721930001,26936753373896771997313703469290259,249914984625695158228834869523219485462,29856964820279139505146324918506264,38944771949623418457329287430148889,212690516020814649356533831414234649370,285803330275256584802972368094839116572,2874789851868243486443135362184751184417565,29856974740727514964384231824331552,249914984625687902164655577960015368994,265863855375867962913309200399693517603,372203474579307724337596985681841820453,5531221893601067047596593882825090231511880487,3479275619725248328983523385117586881175982889,244591987919657472651178308204752180010,29856974723799453788243505062515502,38944762012251852933385782236812079,3114405128403832712753000328021233302698056496500839650097,29856974733472188510733840984478515,29856974733472188510733840178254645,38944762046103104066194100110496566,353584951541336113086410922290035364665,38944762012252295673273344550507323,26611719851690145441419647567270716,26611719851689850257485671195480893,2874788520043643710325391624171279861748542,272548494638800733101555517041198929379172065066228252692533555142985933892523696122499903,27098557110553816461373319267160897,1017796326450756385323303527610906519970856638473638724,40242836246231324721564265460568902,40242836246231324721562065900442439,25962752094399687247816819930993480,25962752094399687247816819124769609,2341268975356205881830385713793776831861578,25962752094407951443202838046872395,3961659608259324773984574411596,272548494638800735089784183876890737636377760196208465796588863444296802942712192976556878,106066052055253374378616006709090222466923001871917217854329680,37159692087263968966286125012456273,4575694797429831498292829459282,253903155390880393487528392235268412243,212686865177201814554580206593533055828,25962752021863695313050305719440213,26611551471292768566371595600466775,10544838505996790878585371873455051089480949450164382471000,281815159004980933183323050757386933081,26936109645077081523396694264648538,26611383109028836191610010159289181,8141604095638547892120304075643675190909192072249525736291,279013575273069304393602369641578043387507538448760376028144156813263945261532500886557541,61873882743110768079272927116355900239228074247995471080002407,26854563988681688700292493863916392,200727544564406592507241439458740343658,265862475865002155865607695309296112492,2918337352985941592883281858904180409832301,3288099320875715681430851162990,275034989381791011256359311656403476666703889242381594288620444998118669285432233882293104,10544838503802665159996993302940332337008033879498081702770,281815159004974888111430989679873495923,30830530399282434370021244626441077,265862476172013705378482625205320029046,3114405128404368115794575498863585692045426701708126655352,253903155390880393044860577660962050937,353595011675925481313622101479824364410,47489730822237565450709589855320293242477733425583309436134607643176473473,285803329839493228493781202322612228994,249914984625687904230690914215485150083,41216391921713714629284258033079172,212690516020836418285482280756957942661,107672989922924603427946649144337168615704443799778809363174280,3248480404210543035688134415241,180786690857339584945564070951157765002,22068687851214777970012093631697803,200727545010072261828227523482348884877,3248480403915305045320213468047,348928272010818129802198241841128772497,341258444614200919313745958197302217302307576102359955,41964343434077515671559410883274785456876090745899158254309677809013166997,40242836246231324307301269463536534,181245383063859461951829717348181540571412602196890,2207024078484563233605714089684230915173077566691773354907,40242836260739172444787531461333916,26611393006504373730557868005102493,27098557110553226165562958680626078,11330096293040006539402480719477573655202960287,38944762012252443247225932884710304,3248480404358008888690196353954,562243742569314804022393649884880686705647547104451547121409891915078661606371088292760121189609902445476,156864157617870762744337563727712850853,33330773490741194419889866047829125159460701211789101822943186586368662203853824070567,446096283949101959950209962,26611551472501694385977413647635372,11683460271360928952060639893885871,269076216827558770603380387439640302431049036008314110331281737421558439908406145626411952,138253991962742876746046859520825103282,273045696436151864687737782663816193306302064639192203418858589090546031297382100380160948,43243127347496064133614159702168503,41297402677987046171928926058320825,26449272401930184010181749831209914,236968727547448260767086522290024252662352056466834517009813836735,289791500574969112473386972039515608002,289791500574969112473386983034631885763,446104400660633770826765252,343615741612568149783125404800753406918,289791500535351403996074101564446774216,134472424053356800607020791140520260550672199455692,272548373199742080695960853826165515906701655833784295228388409480107412514418540263248846,3683341862899705161089567925932725339764185752742676502017886852803266935403058129,615378959296248039395660756,180786690877151461277913056608269046742,2047303554053694736208844093418990237160408,337644682622696886934710375181049500633,2308629782487614741473922008970908514128859,25962128096455789640779783964759005,285803329829580036330057194135986017247,29856905399158139304706844298580961,220660610212471451839665719424819172322,25962752096817538851017280993006564,212686865177196978851373818865549480933,200727545634048443732645679314963469287,3644650234838908665820970750953,22124680549787531966599505094049096421189522412,25962752096817538850997489246409710,157129178440825475785569305188822543174088672089072,249914984625687904231195321779581883377,180786690857339584946068513695331816434,281811264772427466086040704641112740852,63734657426894514974404018214428231956996611290853824076558557001794654601161284753896631704559071525438961751033,1644360053834293268931615558167771929416699,27098557110553816461373319265326077,34400957516636542958292661924271102,249914984615784384064486269554265953279]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5070898025946670815411505826757338930294298154600717377261619045500878476664525859983942021987378584199562853881937098340177230641033981501596645934505500455454734728683144175042931035894848130551348534758028315196494637724964790489327334311945381749883523659399147485546340820282550876705581807939961688588399774328417477871769487251434174726719542243399914788074491640844981553406759633532569968522235292828678144899707422836548961783540521803304681274235032178825514224852731553207925380102885963262425729968392448743263172612873304657462814401881750747539321853193634219542768401149525395392823427813176310592439380403526551110322563701803008674687508660675303486154309366427630873417953542616003738854553336243967762364245403926871041080998555286432934042446358740590376086895256353420647282768972888513568344329729675063577438136522669418374963197068196164159419370617731644295598370044265271506090142175929341217604514954688587514512379685046458783570026280797013629718810946888002041951729310540600586440139659145186206221096712882103862288743532509227879610260485142051212924285119720158328005488758324811882743144417395812190991998373817568241626811466774594499485547128003433223672765418245592043397013480405505522203559092527198843123587285940943308738367342021669769850786058602510226348102557581520031607867187986108021780999209044032021410690401121998888026111008449093090647180864150065943833562877626185626245011752891584621796491278024183778553571844591328373514856495535677152065591224909573275331360547703800678970130124498011911483587059596333439128305961199131148599189155634005802952654070273003215510054744941087169799628101034199701810739071212953938399406263446805713542162502644066447158241215350217420357280212299876553183887848132686066709817760164899710888979779025524296531907896526431800339936578221803870413222227056541777864682004843670794212414311938981775745641856158006366672119080300797450469865125639353989817247151257918365808471461695786521346835895018511095614440633436498160461905402125392751311371923214824978402300927856102286673564488884837399492641119286690830415098371693347801920853157136314382244713688473828046398027404714216699199462526217883634124588686230467291651565199602895802299797796592043116766127275491976139152991094215560617111310961909215251096798740925858602154644385860038039400830982169328620214008461559418832800906379241752737874374627853158168804277667315859450297402544643321926389746070591735181920356213285964030742068877582249951670523771343336439623268095553561158192548681891073542127105244935141287515301513075159167745135617261315352731044168784695268165274310108041409557781667047904315544990449682454097946084371984294184970970831534201524639325356873084368575309260744370994945943944629015495640780415707159473314888750351925770704344412734088959705993325856223025316757492171259850404829281773708658817301611412807419106988433882686952501591643009564566162432889141889522815391776859699033189137512651916538496101558520970216022964592633656237127494397081482582832044495947270434777843488185362749136478561955454242534632384263232153732479762379698734515273631850931465327155542429252433223641860036645481993983474245364464949609939903398678778589303401175799615795974989326732091667739358877957069305160579614816017686199494662592125787297185375401723028801277374082643617612400049519402087079143383212569507033465559821160186897275444090715229714810919390862683654471217685326132556594431366817092294071358309146944187871840301366652289989738278078377196070837976686266486199150364270985844848349582161629053705411995433693270033739372836602519626123291632432413335207071223047796314127945256017075262499254192129542760478451875152308395412921195133416302576811928734472765691914008981083145805289234459771795819238689388401452471952448487884436395541740240891910113971656884473153983640896535106050127464831401628912885291362604032154239975499860459591700543428332077696635688779384284986560086923160136436006183607243487224837187695229715615381831845325094818045908311338554922055815343707588252654806846167959320825512848458036091267728966551532452870089117900379186829633121047312118475137135656242706938096133025153707727379895586000175217097671774644951344652446503879489347970587297834857341848568028108746597448835244939992909590)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30507200270481492141302270972924928,68633269356602826309180630593226020149178294927890970132301471062651712689412042889613652834697614340,33103021951285464729818228757009418,329669314529122173022133540928552866828,29856964829951874786206165037913101,26936109645077081469344695127151632,30507200271690417996945697166496788,249914984625695158228834867315873715223,25962742186043669632272908510729240,252563705030939839788697532302248219673,353584951561122601090581810463697343515,25962752089563983933305310782460956,249914984556359633187161369094332781602,26611551472501694331934220267066404,289786957275600183955413381805773591590,34401264526974473574346300805321767,3288119872614595078127415235628,350936555684355638941192705867319153711,25962742176372263093350481607529520,27098557110553226165562959485932593,26936099727048771907200412662764595,25962742190879372856668437665584180,354245183993957794326849152608494523446,180789044280397931634582743388680098872,24502874167286566609022247913329722,25962742176372263093370273354126395,25962752079892577412450068075025472,25962752096817538760938691644265538,34059274325325842821484664262887944749451603776433654143412616240020751310805777257542,212690516010925636152086164764332397639,3307908780684068547398826660937,2308629782568744379888528690664498496017486,353583896776796470836774495817057768529,227315350279731086245170045999448265812,354245183993957793293813470082250150998,180781498580257865239828013289903985752,389921396235507999697002585943093004575455142535135751990877588961211815564389,337644682622688420911333418336500749418,279013575273069307596053130928249580599597315367031296275931425910442332742822286735971435,271180037271499730046202059476307809388,2308629782568754283408842757536114598483053,29857420400348812579478538015904878,28315135193648142646317009315632239,38944762012252738467188707616101488,22068687851210498055109441380160627,2177954044864248418350395662832740449391733,22124680549787531966617639276617321827729314934,8378084638256816695527608208693713971739887116390564900914186889306191611022180259614199318320252,249914984625695158228834904707592131710,38944762031595994230822947792098441,904040344814216246511890287541567807235314452946588810,2308629781919647840565619933301245562066059,281815158975264327168581900466495165581,63734657426894514974404018214428231956996611331300326698164613961261282537482865607835955590511934673293493408912,4912455596463658604682418623633,3169272790188170816862733472915,289792230989302851790598324310127547540,212690516020814649356425727430185981077,1287211729547928504647561370817046115738516938911126679,281811021314183953288591506789509633176,2221512846854096914723077707801737365820570,34401264523347253393620483181909148,281815158975264327168581929058360890526,40242836246231324739686415571915936,271180767418438420582623331999615292577,3050580465614582504431130121379,351586728002387961548005855961689461925,281815889647099267244372945263656178854,271180036964489387983389212711083316391,249914984625687902164655577962431288490,10691910169163352806344408622477431478374183553507003208876,3111230569535686357720606237115954176214191570626038228862408899079741052462426658561570286316473129350405170651946914108607122117807,30994037522090575153807239197201585,265865153450081387399248813215248290996,34888101777375073651259213396513973,10544766670267242479504170262067411754391035626378985215160,265862394705648344612942549387177366716,562243743136751557030626921075340281554808982834588924319390700957724771098431825203703724804531817813183,34887487749443295939819111531877568,281811183622980802515359192178484319425,265862475835275876673440246468148991171,33103002145452433817909320525550789,2308597215752661091839489078034325314999494,281811183563557262187635827371307963591,271180036974392908297564157524103140552,33103021987555305858152680596968650,3169280052597579674625787073748,212690516010925636151978058582066205909,2003795266946496588838275863450103894021344,25962762000337853134059480454010081,4753999269073820598275452966115,351586728002387962581041538487933834469,249914984625695158228618696741105702120,3248491284690277327364642051312,679723090052084375402527431775434642603960775155161765950178378966631482595809598598711400899653895800195670858798326,42269383506330724808859309045880055,136649413880,200727545178482882498184913062997464313,29856974740725743986883362989511930,22068687892318255800852101250422011,54455112777958980424961,27422946905149826026989546490664195,19148456740462739592814643741037828,1426203646406363384273394832645,21905774902143333542426947486848263,21905774882800077508576728058008840,32291636405231357677767748917237001,23853094207694261821410492064830730,23853123972658047144816119916893451,21905457970150020451226353882207500,203386325559850936588295129537867519245,36835133924361464071286379633546510,36835133924360283479665662222243087,3169277632975053047279622984979,3644649025912980896623501022484,3644649027684030461684249826581,25963197755239945819331059543708950,3169277634155644652601455580439,3169280050826692261144004302105,25963197755239945819309065552827674,5159836853209985630387390551323,30507200270481491925094298313004317,32453915507237153225034192329905438,30994037522091017821621812698256671,5239102497590665219607001961760,5308427139790646515001352918306,5199430377267353556949168985379,5546266388730122256313482351908,5427397541800995218319548552485,5229169955971864506967905408294,5397655544949697129464526443815,5516497788721093635854842369320,5467011623058127387116320527657,5120262671966055852052971722026,5358043881839388128300522247467,5318272621038750063339484910894,24502874092334789106400322591855920,29856905399158139304706844298482993,34400779244806634040597222914266418,24502874146737336648951355551454516,29856974740725743986867969558222133,29856905399157844589160423312758070,14117468280552814810171017594803511,265862475855098636879760462186579236152,265863855375866753692341680591165986105,20121338831472439782021949282227514,249914984625695158228618663747165918523,180786690887050145741343654714395563324,2003795266946496588842850655980383863051581,22124647882680307497095562130999490004940756286,180786690877146625427060645501893743935,5308116408388396331776202835703656451886126401,1484759985806680734566151157740958848232116842340291906,204621648525601571337586618223614160771671452456259,1287211731421223773748432406832740116984855020166190405,1287211731689061386545984753071077159515751818330379590,993848156205877428237179536917616913653569662451258695,41657524977319448158416254658033963592196535981384,32887310717063413337113088666322112093838343509321,1256565433631104762959741354385820768939030646576018700173333348666379176962193741746547335664367189890378,1676260544721728074391595157167801099542558120644515147,87588128273402520507124119655136813270384987553759181552391501,41964343434077515671559410883274785456875522759202093493273469692433208654,395349150418507196357482475865375250256077173066337653430227163211582743516495,384493642052508803036522696020810758894833112003933850551528014710840887612752,55635704398676391728465,27422946905149825990960749471700307,26773830569670458164952863059580245,3644641772358171295239509677398,3169280052007283877461758481751,2024938603666169535216004166485509513475775825535494997999402645585645663402733442107747865944,1604372926958157698836743419768482128931013011853153625,26611363294734209913816903898600796,42269304273331178812230928261354845,42269383506331905562609613042521438,43242939167307185580800907216590176,568904195999329347381028382304314088733596615569670468154778831395776836024858185703996400321872968220126811348276577,25962752096817538832985289760183651,44542112798440445962242664922518884,21905774932368840270103697900541285,266525142820899725212213215359491380583,3644649025912530536666133599594,40242836246231619833440647257560428,388070205934956382462776687,26936159162678652884555691091957105,33103021952493062383989320865027443,26611551472500956498200064340235636,249914984625687903788257317617523234166,271180036964489387983281088936362644855,26611551490636024402067829469484408,40242836246231324613532849448195450,2204197769583604298141652892413802298062681238490048093313016743032483398097675917956046132603,249914984625687902164601508378623776124,271180036964461581656322210144965105022,249914984625695158228618694538324350335,180786690887057399443330880924664698240,30507200271690417996972081419130242,249914984625692740377231636070634526084,2703749302401941072917420938631,26611719851691621198959957067961736,289786876145961771415217476801295685001,39593719909542588444285720059876746,65887010150625506511631089732596156705984235308453672570164621,271179956122054274810954279288916678031,2177945404801116451703865372547618703938960,2896563935017990779398043879188531699062161,37159692092101738279995128829875602,4714380351523042100796253967763,4595523598870706588606110537108,36672844918835354475021980060259733,36672854840489556052283616873846166,36672854840491326993900825030858135,37159692092102476149758077211940248,2177945402042579981707936028535229224818074,102286267803,281815159004974887521045105129060308384,1481004571746467187767210688394810408146337,281811021304280432974074240026029594018,289791500822561956329033541093208757667,249914984625695158228834904701685962149,180791964947377231140621025841147811238,3288119873500074831258585699752,350923493198474048044319940170211464618,271177440806128793928224904897704498603,212690516010925636151815924593944466860,1595471651057511637145781069908116348316134054427727277,2236790345204956075521948023428352348639504732788613810450045833652847954721060189697190663598,271179955834848555524960163888471217583,18724988893095348775547816979743809554185463791411881395614875458649840552049487066271633613526448,329668097554835392978500526735466337718,1644360053834293268934271925358578165552567,2341268975356205881830385299460412090521016,30830530399284353119635293014463929,12176773166748799644962375064497673980281460156,2814859607345034342104000622520375800075709,4912451969686127687807693788607,29856974723800044570458016686970304,249914984625695158228618694533759931841,29856964829951874786137994779203012,353584464634741726735062828236680893895,38944762046103104012139896580642248,40242806535669791468611287131788745,25962752021863252519119547878774219,271180036964486970131641859677476361676,271180036954583449817358817478283367885,42594090240179210680047847661016527,220660528963983539463875852525872780753,32454083870705731396463146419361235,22149460978615287249293143823652308,43243523518530599723453031593022933,2814900152450046574232880324222248418612694,25962742118342052648240021454493144,3169280052597579674625787303386,348928596598719402675954264545849152988,138253991913213185178547718289151759838,26611551472500808888218682208196064,69180182255903496876987413768160168998037464027392130475633725288595472588423098755117710686983296481,38944762012252443301271327436412389,38944762012252443229207136328717798,1486422505706690099261426303436771876247015,3049090863753708684814371241263970011649512,40080557174451183692190109838808553,40242836246231324793692236832839146,446097317110909466358945260,2373971310124390039708249346681830655825390,291120647708510662520489239448689251824,40288013329350044784113,281815159430835933474880638420690146803,281815158995071367797147947480680502772,249914984625695158228834836529280620022,44715231907040337171959,273045696436151865460881669666877879912508702044619017679947568100010105629373658767300089,190364379786527528689797573576860951731489330009594,37484250264677715929505307776456187,38944762031595994212790944479876604,23853926181988661291393373482096126,38944762012252443265240331392652799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2412067174678646579018485624738371484282294010573647762074647884069358530403136047566412280833704299808555694508041273422400238123285873552443442880762502369154529009833436522912777047288849489226877978102282913395415863558720371314911144776911736509250666274721288669203331693962620509546550459962714298773636115358942845469337089518073785830183155122553899549994480047467118291608666691013889611962238669726817907107564351457008326196558724045491898422180149877351065335964934418544951022150641063756042673763905024637791656969607851452395007241302740546179693322144094764061347167777513107165272908006684471930580373911552898243431983911070974414898181725612565869219235137998153817116546963313923646698414358352878406461111397773442695665680618445135557864347663211060370421640553314910457769199619325043486302762722354386956778038785553361576908942841391260750794783989536085927692685399919257619918334348334477175802682600819999926758144235067342200988845838791364064016352672955010304486925418871261650540870424189642895752142802673923164061929618352201548463236253590209498759659729658248581875396557493441715621880347944798062803884418373368822147941495739677138828654144584614292319145587576550350787514446160014673995862675011855553214385243369099684425069162706299233899418667703303183382727172178302029739412536317393881199045498431828198085335839996758229134728956391470055399683502510310482813726127574106209888766522889639132855628520099291538979761208141754600957073381140490042988761276902956363375932009016849550066288017934804940708410856735017587275878151396306100061801539063211835887867285043004417697890583212360831451900565987523645891451698513418739357525924572844711406542999900914431919429558391981397353940402061694651141145537352172990287358599520169547236855007304695359865547965636085306447613193510296278417961083100931614171548240477266632452011107847388624167583901082853253245247992143858500850190176068455514580188052266262968043994714819032242012218254998016868990666988357129362737369275276417291952646005499272367735972745839747426550312868223771691056657187013373151024458483527341339065768672231843010172020257498866390577598820382286259218528715911894164006180575894541530457833671316109152603004955034045599228981516126418466126412563934463758267612991275250900031087194465158360296031763305957703885937769749546694021610512674048283352733886553499672787118732316095282718852569337531015951320877588952518906172469870938596095614227719049392997249846725626355578001502961578886410271920334104158252311301242305072019546329402605990003582029923610633174493887572524405082374283672155823487922388214425552447016309560051749858486097938171542816902103481650035077964323559166473525998363360749777636314240412667956140475476910550749166488867051906876951852136859871075754750526613991085314108524277412702616735068628467089237313675102923229016596339447916988253840110988546269040564842410677618269583360058682568017607624624385483687158841940022918069091610168363746052277319991313081683284269579601914717105498926511638433741912337853764957491880444250320342939222798307303221349453165724858651744448089749255492694128446983143518871993353510294869785925271753054178956643262156542678700008929991603565103705841288332879805083634138152527283583364143745899724302575471097547958162840221600755743550781911492022644338659172957254083877096218644666532740540911373054343465109956515582133876617408354438783057496812326443517913026838650675483567369380815733475135224909342824824670887736674194038587451501488486788509214043652035601885697239387617123137901760902722350392689090905458613737346815334380549184374091944280223960087803379704285466958703228598033326756421744057438540762393277019964594912724440237710173886209474428640140512996290621950746383599874840845726950096157261045188070560279732013049677547708745300573054705869690291198471044712898672031422499859744034460937191177096261183985806069335483342975953866939188246512896722111429011022768015130591860123603552991843631698170092316548634226790835874363586201933778274863952282105707615277689337783367557180635782209881980100220402024931508489590962653801)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85175121914984847411010289641214995700870952781767129659020801,1229731421620663083461420463994347113962880834365735675981545751646800242548729993241842274322396738229767,11330145295695090796410666288185233365271647752,850780496270947030184693009000118460968403774504092543313112045070,37970849813664483375029323817424400,271180037251692689122488069902327092753,4753999269073784573876480513554,3248480404210434936088977511959,249914984615784383621548170824005752344,33270079911962980114931037678875597102061557530333798982455173898849056863142662116889,289791500822561956476607513468725761564,22068687843956943137421666868925983,204715715834702797636837746145348458016,21986785683805287798545153555273249,3179183572912907672899575453223,26043871829302538359198280382486060,47371563053654512604717,227315350190595777524625569851164005934,249914984625695158228834867323659359793,34401353679209778997006357381781044,253903155390880393487114028083395925557,212696925777254228999785128522730083896,33103031854804450847416890883315257,4605900745143300458184278190182020476799991201266291720041878413465509420676707865395502688178615270180656698,1731605423074003546029249285268042969247202512980219006488201215968149445680772291642350376510,167497332071614554076065851949775328832,279013575273069304393602369641578166008103626300275454236153437244517436374815685871932995,33103031852386599208192030580414021,281815158995067740428888890052562916934,140914882041501700103051437748045518411,2308643078743004110782889855404146357966414,310730538034714313382958672,16415090826825213277970147000060749493430130259,167497332061711025497335213353482360406,253903155390880393487114028084201231961,2099763927886437872923593250395,44541984052677983956524303715145308,8378084638256816695527608208693713971739887116390565257775110726632777014332398565458158036457053,353584464723875827563219733036420634207,2703769857682865580741826778721,2814875559135797818339182035558522377541218,25962722379003040958084526076073575,330047521977629370054973033,34400759436557670040780546606634605,4912455596463820780448492328558,3169281252668854067275066938992,3248457433439234608620227499634,30507200268063640538033633747441269,30507200270481492141302264798877302,34888131550802225155689387042215544,30507200271690417744702327195735673,1481069051069654847481852208435033685628538,153389335160046968134734052049050386833377764474611657736002595146017228357551319368297179169889457788,82974010016123580981753836886649721822794521335212092830789308266496383186719914669284288937281616019945795360382,435152681093834638534335001962111718580638730295151597318790707714302881830527,370019630897844278608576322894724770413174363920728780046595816709851746408064,2060145019191591904061881325185,2060145019929749903983484868226,30173936540874384868365367521127997232113320587024685302149859933760305181123578173059,5278679097571677947133996209796,181448059778648693757498328056246408837,181448059778641439907432735099429426822,18323786507919425374086860770363668062535201769816148505490637898983119282128764756179746083313287,2384853701186640497259070895786671510066824,9220451074183046821757665455994304450777031447255215773322,11419359161535729140109969975728502133705283212,25962742186043669632255315518953102,220665883629064880959728941110247462544,220660610093621954070521570096199374481,38944762031595994212804151236105875,26611719850481367213785215750379156,11419359166854344964533646812591628272311932569,1676260544721728074391595157166590254937294052482651802,980554908393378670689491457693,167499928180405556846685500115184260767,61845524956916882619992612802225418890183101040519509305764703835725928097,271179956122050645967460099145922778789,271179956122053063819099328404272191142,10073608165171197054056402343277188253163463755694872284689662652104471967420047397602545357209053036251190954,13143681514011552953858130199951982725437948920181880723117,38944732321035051327637748905186991,33184409132009621439287648768104114,40242806535669791468540917581387455,1077428779152572397143696617874051021678472369132337976039689950063522203025992636014353097421305542350528,6179716499684635618742516073676149227815856116195845740226,40323936174083364916466161992636099,167497575985475619003102206428257195716,1312283015550611154988527487906836980700873,13470592097883467783105317977890454580750653130,30173936540875158120144814200622374648738677552147113830674833426509620096938590607057,82218968219229460580328753888158462485672856655570,1023782637246374174374468139226923248000974142375565013,2047303553972545293173969242081879052162774,25962742186043669560208717403035352,341258444614200913996833975057638725687079334980982489,2874788522477691342063081152862347763979994,26936109643867417779956117622101724,1377625206665916067359056995667181249959645,271180767438244252285369801768826574559,44217594235110612588481478073161440,279013696712127959450006855288818125132392713095724816396528715676562137664714454949172963,3763488853012987520906568308453,271180767438244250514482370692709619430,1731605423074003546029249285281207809395488615205559860759463551460360423321943962041570825961,66690969631197032296141588486259545276733544048763995127125742,37159741609703309695206124794844911,343613469487408930241038062815040083697,227315350190570389196951915093632980723,1069699889406013868998261839606,1486409877147907927196495103754901710280440,1211813463683240649777143050957540875177410369773883650814006531447483519943765234665379575946164476581627,285803573664154903513878810671579600636,83086567264701361609020360454845110016,304680889656842064850818818,4753995642296361760984998614787,370205900027974678770231356408006350597,364888988044835015278616128166884972294,2911754666534079754208972740359,159526183283815438914518523382678689545,2253086633015631964212095521535760706100377803396514026823471222140583449508324009606177363724,1225138159395223760795908137533545806305038,141577711217099496319887433757297579792,30173936540874384679645740449240885983347897459702337802157617160665017598989412079377,141577711217099496319887433760250795795,18956123469228625498762482120811265660186367765,63579335717406743266675053165328803386976068802326,1780494286506031192197816121824784972736437136066016816675886637890366987963229893771629172503,159522208010750405368408703335570085660,1306833841974327220991909158584722452649758,124843189690342848091024993526790741873712871094746885606417411811575459059189264606304034,1306833842055575701650287236786901236848420,289791501119667565757524818067067639590,29940005911862272804059420346980135,30902437375459032932944376145757313012176550030796166874950789242020826588157041710889,38944762046103104174284890556077866,34400709911701510600104263862720299,353595012795028115630153512276848645933,1644403253825741499600943934173685129615150,3831672420585703273945420019742591548696688969573855614466540440085778290398533427,249914984625687902164925800543048963892,3288099321908715335158465959734,26936109663210968817620531005495095,12947516120026046677077149256520357755266402762425876420408,562243742569314797556523747068865016925457148534149671992904627478334789612753971825339185565980297533243,21905626349338176376777806958401340,40242836260739172444785331632641854,2015865205591647052364411136091317628068429446899275917414993097274631425255118658,291121297022968533017237208294028416836,249914984625687904230690914217901070149,25962742186043669524162322023094087,447606166437992490392351740450328299844841674001001433064397707082,8378084639252616546476167954813361917930038071533705674827181093997846610453001489334269626128255,949720403952745585118725289129275244222773832759846643435174841141840711262050845815127846256913151170437,220665883638958728981813157163832842118,45434875596309772331040014178817927,220665883638968400831200044745595852681,30830500683885788242436133570353036,354246563187936337726579457820912326541,41216391921714895130745019278202766,3248480403915251002112605722511,1213337482574079236050416886912039377805979827977821617514705496151958,1383003664255448561511498460008475483812771481052616601,3248459852176353591022632310683,38944762046103104012137697557387167,2177945404801116462586411520497713007826849,356905019179506169472387071941473015715,33270065087860797223426035939384779380117858012202180150370160075701417884391262394278,4753999269073784576075235334055,380176407275727795746611374063621244163412610817038248,356243407552692432836389369606797596586,25513157709174282682218376104739414928141933905928956340705198,26611719850481367339888204340008880,200728275761249002707384825279825778610,271180767438241831334551460740636350387,107673039001695123204156973416685024460807114910776816868726708,3248480404210452950499029424054,7405826668990339655455143555888901741899178205972399232952,281815158975264327168581900465689860025,68633269425872992801582787820193627159490218268678812881702059167372627043042920052617330710273071034,1017796326450663813898155357799849828476367701811500989,26936753373896624423361110571653055,27586176753566502289896292148352962,26936753373896624423361109497649092,26936753373896624423361113792878534,58310428936445423040154049608007468084591563497910186502351066922830075849,180786690857339584946068513693184006090,271180767448148981820602349378037618635,167499604147192101635728553459038296013,44945903644966468406768773568964820125790593193934,1383003664255448561511985237838963123902946215083481041,2341300876746955265890076960502016124557267,2852989180669461425902186087012171017164756,265862475864977976021049838185816266710,167493032161160870706969569493859604442,356242920626311558480870442357241288668,167494411364963138232635986352388970463,389035874895793182877790845101317146921459336378605186396909483147646713862112,232516635262131142250980243486800922573099235860610039042216345877588368168943,50624629884275727585598170738029812174772983938038210835519476,27098557082746899278730761104463861,3307929331389984325761059297271,85175122133508940499292995526119079468504206339053162094401531,26936109630568790988305223232165884,167497575985478037445631721211962857470,22068687848796336359231651895089151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 110585198556702934005786378586215466809269140225669263850802165915386772274568778677965391547775173453679343017064876335365531524199811576324872999095553348640850490467913204663011396228351491140807273576479227426900064183808430945688029516853659157614972808331515080179276934224207419808361083048361507920315004760315399203281292317254202873933828526067886020713699105106416116154442075302312404554970231555880932550707834187518890061854317847538106933377194165572923879118448150712838433861708645923720453316657101772383229254939505744057302680230275407859983462214180280359697547418940751410148986617573739069189648706040177294994540922505693692862929271386959952092174063582534868058769752341849944434370846427770289100320197465442816038889973473034344550735036672943941930887261147937461679505078660143228837436800849575392413622632634552739048618378011856464690256870017109722051938794933929458579957433748030829959730586517957486177418786520042335773594064916128893199862147580564334631382924906788148795546922691940088153854202386034047462266495417161989379926536459830322489728509985923573381079966974232688450376647377035906897458839559241877265151596939272836941021494577576993246390577634494224525516345732830493412267421353553340873456146491003042794374699962885029126361815110651328859263602015853129262231506622398040483714553241163552500058218858171857365138825952141392395635003757403984073824833440596185535691670665185820389194792371179691923258772884717648909575757698770636699487063726516152416794559939011208742255434514935260113457465409277847947650996527324904301586847439442963075217309550758118490907602659526464505619928322241181636882449145827155852503331827932789469324200132965595302757768172711221270245685201671289496686263888055222742842513046449805146487805797088901273863338945011847986669895040731652826522961156777208781502252397422832568567071634039934281963453353734485046963854283139572682742900899034920769312154765564392199385406846510808329923032639106466102269767291314439056127494756473552073192829445420910087082791823683968712214024154767920897083333895710920119210648988624919332229019449753119711052399100815236978075329957991615884585134938827104897200199470175136901780176013422459524247568693375606559048682357019549555701353264604328415888213952332586788637191124764252444952737243231803126487494462064802933749408257604850193815384208758225366020762330276020053067165510184256549942702517211951626165848789678550385812292670269380150611151056386279319361705783559236611085137004282153410143188849161246083717466210027487168965990251473682205176998695240754329988176438530670639147793113107202331097251608533605591406684911059726363787357973644681790420885304280541107821428150810936315165655999374214239042200465819911768525521255487804816163961798553050664154366363665847918752714824470140505553248723470413187986331109792101969163067730824052870590421918332067984451441274877173936024588118082249611215864212543006114483920528761281372718527556562312954313712109328365857206328685293667222183020545473377645286626478362600888890923674313736461482420625094509935695773479706221025178018539064860307776790165198346551313453243394193801705479433311852928562896477997032974924985992493083885132247143465505266576312010043054036843289703675905496515363497654979952656286966741494743711887422959081854206278526553650512289749540534013569827599464677508821648984117366543275654553995000001077504539716488220001367842109307005201767498899495263087164277596413484362405136328146378000581906249724475420838434861398550076832565341692886513962315035796226204386521457000200189129255075806885178197685151676165263112236643361826805686982896036923036937785995152008889504727449563620091958744914008156350472415038400481159938054)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [50624629884275727585598170738029812174772983919993026000459776,19179936787628131849945288577248212249136764929,29856964820279729855037263354238978,11240925975365180476421983010104893158182000648,265863855068857623359001335084450584597,2308629782487614741473922008990699723429910,265863855385767855564563582384811284503,281811183622982011441178835392545429528,27831225151696610432049870189730724844364130699207434394472620330714962003,44461240692661325969784720385841236,175401428183101427229613827673078337083423846733911,16414747872053844405286510207037908258827704409,27831225151696611069597948205688429549915766292607420478242833241140402273,1484751216127785373920747068845963134423286490103028112,125340695222455186273861290622263817743904674358446653245849404250318983691800564028184990,220660610341229306806854892787683695010,8411471669348526975185967654207475986107388524586625357915788254786070069356258445842277793372579,116933601937926906882782451130246118097861403417000,167502849996224649750518821331358095786,568964071289077572612628319708625224526065755621584319304660477928200219636163170190316484658994490743253,75940167275730803937661955933024951778750855506723066772601717118523714309909395186484341058535489446250842910344380776266476070853768908490815805314706759981278633989326029232487664141017931931780749823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12725006976786246760436883831310111947150646512041509445809680270494448474401925792464663948392841755779381848909955618131117191141754795975848766599686032528697273487614738572544846603915159449227262431188108359084866212811427237177525743797109937279464583011407752385102569219505207973531939714970688754709098577117344375588641638451521781991202174111867930771852525742812445692599109528722719593049065943324578295761941173389642641397180544156200213781508348562159310463272704437383347869608968223814937092225348943124042658097103880297972845079000409155945192273753731171691362340441685039245624516886257670195964691587459396602119946677733410227529902438599420115846038245125421953471685581219684326260919223684247659959336685532235331778029405575807138213119840743584341939421294023473799737337882245388633497593663899093995652979025688991947264415283365106342001824526465425343938100783960499788686222702314954692640348258500120031443047673461053626948025525902800113673659444223368301010690374020390181249364078590411198599092110995783999644579069611524518809490259757077619987815084630002869194009146878811184380905268769752088327802261027359648697416299190594538765439198057883014717435233386976332484739887169179763804115628454081174528066943565519987176213694649482328050143977413860360334579382725125227622773764303065297086855627527444284323228095943373373510397725221584630695896008466615002150118445869528005050880332334604148633979465020068110303293502325904888047582050305685535617727607480104416356715637283350795434145149741712955388795461663070781472786510292554293827443096377925958379047129824420284278329858316922700454245108057164855501662228213088954244166614831597488206491786063994092794929688415059092978613886794434414641760694037037476851777172937398789798378202295744425551676091164773174180757553825964294230719581312273805222947128573215568230394546854303596798832642333118892026442447878733454705329624495957684929962293626274556344771341542059245472977782525246538649597464903491937736094745954048957897537611717815373926228360554255068078888986557292732499120705420507781970804144395818529760101112235731948783502529749400366094418274210010138702495255771512567996914995837498416957596544606558515796714709264108956306179665412768124647004179377879152134052685333599512761155874391914441445659845800272235913023017863143970167958854596302289611735189189115989413445876940260817131542455168975680410458959343851308349012226314858411922182548205157973783532304075611681135838393237662571108653505871493950362480852749183963682200760914623646044413988101736760105188029652410675791358095046785758767643402664325222805373313372121141807973613001477394534047283422691213236594317618424198043461357056863791917781432338806692044852090908684603681206993301808686273307188512370740649111865841640063057027026)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8478225339786374160835568900534886487216467473922836797249536640923665800651335083260902065150531,369115115628619294480899325365482882068241541730572451877826511108629689276997,244591987919674398055266631612733233735,43486684641930401233451228752943690,13070103765463135331502226614322835946057890073998031690316,26611719851690145459447255248673358,1372141470727258273631064972426977597626965,32453915510861569230414072198470297,2221530791432040011086033617459168863328922,279013575273069304393602369641578043387507538448760376028144156813263945261532500886559388,26611551471292030678585439728966301,353584464723875827563219691251489118878,200727545634010967032489831789606673057,121319354978374359577964099074269142554329829448355,69453621983529977247293044379858635123486691769550548279595731973316162592548679911369613432238217892,33716386529014760613727772704205527722273076948143752406243630765837037021048989848106785948486488438870212046354654706801317,5268819102129108300886286178982,68633269376980647803261877199650087396756125562480356898766506284863200942394071270009759643370527401,6179716499684769445002413943614327789128023081047477722065,38182532481025011572831709457890488186697249604625879271830469921653509903802771149143010179605969028943674711039]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 354496868254409372712492770326592504670637188216167626108333640046282436068242694683743744619882192973354253151700321407183705456238868601407574126126730406628569752225451786977352102993377688194606946311450224275169068372270710668870387361476652803174621507330049592398337143799945085204930678285571294549956373528814053494297986549617013996438998721737205569775253827107926897683956478228363746149470949908963639545476661856147630673909018492830214096198200776134199212047621818694430308658089212880018357562185773055538687490745396639754566092529702143258010208875302352009062699613355758547459678827217230894757912651304475901897591887917046798572071167749206545843982944681298215669739402619821928778197873815464664589201786642064940460056960126055709634945881050566118973855180491091875608853546409228236073995473206365961150131183317185881186693508069571768886168354093284874236665307270858781973873304245780742946392777561329172670414383628965387500535753697436596931486259708374652158433445186588915728070034626786169834883722957832405243049329625642706452331979819917174104031166125582091663574721054034974757674784525262470761395041604290007407366964628921048335742484076554861463737670594509309541519758710606721303303517921012189874019246997297884705523225896023638607292265147918800603967888138809405286834305762776631093034600929771105609528562492509427227173120330688217064112812152867570364924358294252732993372511692867718765030304581158457801892429078889356478715462896775526212982578583981708851482070230589853727247132342801027759198039798886913242244412947163744176802309882569822735844355357900546652240469629531915583179220434296008594183011194387102313610164122719999087814463710812034189817615527765898676898586911235791177455671075946669757126770656879384946584839960028971423224321655447528826559592328211958142042425913044360905243546858717817150544723863976702252521939933799569302301621539557049394594881359078683276225131800846896776739499711105490024085262675674791775907151529218401514325050067844016238709320413554121023167936967946773071566830226100819392586015031045726935271511068162033640040149392026305857803271943142852154860042608460976025842838062728310146557805045132972634873801034640410506261717642420617159096767798860799984113375708423216139652545787178815047366865531848762303848195999134817426848026527107872946143666698107014726673223186879909159813929194221558353878932201384306694338696474272957945194820843261385342334417423677389488141020165733221754077899439390351762890587341133600058944288875206475309234362474265962802232075783257140972168539018721055854232430820036895856307113189087409846198948445307947061161709709300887562614187119476477433743811279808578042690793234595429286660070304310390299571300331353090513422095790998396755225417672887441203080341122174220580685704)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [180786690857339584946068480707029900432,5486522377953713192277177360387315661870832826,8478225339786374175694951706525712295347496511994576832037677340419375468002083774809442441338217,29856964820278696837386727805328747,26936258217225494326579274665303405,2971915266625634438304588892829137110582267008378727208632436020096776646341959023,1486422505706690100470352123051400514084209,2971915266625634438304588892829137110894499222552708862137887414148246991292079475,109370914323792335451538933653689267045487158184551482258541731477237195329435383854223745782469107064,180786690887019920381739585985157635449,44785699787716738831225136798768506,364892882584409703295672612374565231995,2177973983284185192088931761632634967268732,2177973983284185192088931905767614252424573,16588297041233685932140905634100906969420504345401368129908666592627565754931994309286089387679102,3248500954916242623680628399488,168166895938199380744525814365227359620,204715715884220399208252957143729347974,93547390294867470473851696932787633774436465384839,312791155722771952282353940283712824578484240132922855979465925479584359948698199617095254600344265667701862505225611,289791501119667565757524826864502840716,522114313641119864756406595655800500440035223950413700252071701593263879583965749865924864824319596021338404593868173,271180036964453118732646767208907840911,84329412649726619012255129276856261233848859590973764719314415298469031145060925597823698906669906098599378820499,3288098111949878052395382513046,153389335160046968134734052049050386833377764474611657736002606035052969827582150196284616986472226199,8141604117560938647612656664960098464539896412902682369433,16415090826825213277939922969126644033258298779,249914984556359634515380985599364963741,25962682697221200165817739172126111,281811264772426257750606972362654227873,220660528963983539463371422983892344227,993848156205877428237341806108847068824440280237317542,29856974740725743986936139547647399,95714720359055175908023576187799870890,10055266896298256033928755144068967105701092982612891468281204371399470440297088089699957774269158799502843307,69453588596499881215655063521470967542473338189595450997968104326075416423083855541315581661214252460,536890516940001090375127696529752057556963699642133631497167010649723255188251990604482495489258873170895165169180077,69453588596506844469510110136885039906181580958199628096088848756844571768584043837770403464062541230,32291161032627871301385623163084207,249914984625695158228834867320438136241,575683852328292181994478039527064051171309253559352507881518061015890200665260255847735776023798880509365,7890584959409798810725918103818698508196450648196233979684017897081934386321913698838582801344335182195596732,38944762031595994302880543442181565,12688121547689345847657944424627776868805042109075841006551128953054064516706341936206376950335117240315277999861914015494981749292954119134191558087,1512216050946725605524567461431026370498181841751942079040609276349025362152787364277349346744479092699067161423605814167869537197128268768615935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 609926737348195467385272285906405602175890376345128764071228163506039450920564185044361014417242983503119399475847097135270232998957560639426241481436142731590448844895726303454954324006010041300878688478997791347914485538883715953417753541987393431996368633872253817230074972910532625752927693388083570723152912757165632515084980546384428015409709683167798407044576734758825921412860352906618037983003611068672235965832512617949165138782542976649799157271532685138186337101193676710645071918409440519560995670855372095138779955121501727942447339330698326097293286661370536425763393891639461400744913162931089541293540832742454807320877435871078333191063521507218127434273454538884592988027267781854682611787874481553258913628413719703578648994810316140555847587151682868630423304601369961112645343501256694397074831668103089110033060618332166583091910428337931919823403522945209255124499288595329717927455188815114738509993261680951650963457038771983473545671812569788681863429058675574628936192625114691856028497549789558086257870668966885411362830115028361937316868388151746162813278890772779626843640315961913075855932100632820025615939592909490529773707970128513449799830293398892304345737098829262825884595900133289868061510248783181511176693752943155463189673151794056635314542863896704004696296890487748113402255333622390143230258030124617679348414656411101631421274054505173020963818354424011636755495880062562234772045685186061461117651651180983553072878929408545530029413216441644073720735192553007219413669240876665278550956370824377140438813093761269587397795884602720308587787187769882001997617197227903198110882939789121705041509843037160942610373466781891233268153209121594637226093473662832576693661919618906956919768007920132764989756811859207665818131581836040483556703799778786696993354674884438535710316498217551019553182144516994179760037399999986537496874427613503833386361780538570527477997666476499468581796162309857283091262202457697666400894051282710020776778798899754104179259001238359729245619450621208864278073597401799714966782653821172874333528779576476715913393863075236657054799841693209088107648023378726621914653724805974291076934236238615382892060093036950681642592490889411054941658590644847067929491497758776457682526463732427480899973557741786923009751229359534258437028192962758655011746507081314963656645406412224175739367862480883826787042523604998643323192551691184557191961941565421048940226826480730147376391014592945757120045855803472335865823365028192178192381179042313204118456346294625384729328740096237980580944874710034069561882858822291695868866649914547718150109134968578793371529042978311141871779743922810231356549241396834395532679391980434971658947172671746661964878700457028642019271309764130382696435786427516799669072072031845355477413168343819955624248957435361886487244746266720523555930518102760333868181273640298426990079675861744)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2559086914005689284917419122622508965764795,21905774882800077508576728863317692,42837360299877385333459056964804285,61873882743110768079272929775055310440910392639517419519942334,4605900743776268755194895737449187586497103033750442768890580954554315289069943862954807769249904515871940287,2285765245739178323663417672046868438395427944672069903239454096065631801332020950873702407878,5069029512873023438293376467925055342785037702155197004027428132691661,249914984625687903493091373850136682191,1400961865891750084465633453931906459156453945992715987,1034939616673141378869012659488001989178161195311837986731628893143058761582753167846435561172,38944762046103104120243892710252245,26612591361477507165199202326421206,8478221264221176906173513302474572027143648687448414577622157669055439836861886316620885484740311,11539956796274453155646572460596836071525903257678173687332083613328235201860682688361829217968349595920890765803621399115988158172471003,1604408734238964923575778960157139717014373053010910945,74125583746306014296586458856075011195848450563143961476701939,591068576128544786102252747270299777223354261780862062723712650164890768466051494938030780396875047962176123083792116,1383005125801671045934714585829428514612259402977550071,281811183622982011441178769421579329273,76360477402574300933984055265546285008903946923228893734756277500556329472802864623092907015690850305605227355898,625545030881888672430511103623504694150732535642461162517721736007928787395851398348612186653327861374315172473183996,181446518226377461109133404569010806527,61846091115797093430004476394898834823089169921600185867659904880554745600,72151889094243591689424675724594756621013843366887283265265492301492888266503990331523344759314494855290055401217,7549502557614742061557219053118913646021049719499101046690617069313794,249914984615784381850354494976449847044,34400779243598298606864944455753477,981853611866764057875237773995933197411611522766053126,271179793575574144163236001569347215111,2052652364263131703673407469817862817947401,26611551472500956390102677898501899,1022715409943459069278272486412806881315895208815620346791021995061946695839781094919438081804,362782625320512016394603136331681776172344989879126244794129717709357175807757,362782625320512016394603136331681776232238009527200876653365908134999081885455,60127351070441565095375214361112402132813651963067820987282841617026561402214921694478849091283880493177240657680,40888090232358323292504576878526129275625088646008090455358657146570093621004012693324736165272179528234568883985,7339764534966011364181544721815478775978228999397927145917349878943999646142542660449362258250932710468067090,4991221952192178136292062607241959140090953203858409479413903693565328607174593785503389009026033133948083987,4991221952192178136292062607241959140090953203858409479413898577417568141073155166758132209385308139615788820,4991221952192178136292062607241959140090953203858409479413898577417568141073155166758132209475399926056853269,4912451969686253841373817511702,74375002863886626605571249235301600994034904299056671253053822775607457412615643275916084297968230167,826535263452206253576911574950729810320933549249633255790316483511911713747468017158901692911828481449752,3169272790188116745079097401113,334955235183479384412197493788886051025920726188098277010298119344702206943264873977963959769565009059537561657122586,492563259969057301261313756046232980426869000071746118842065671030275064607541201641576397134514430213262326697664283,492563259969057301261313756046232980426868999519579433051603286862433464905631137683958487406366443258400788348772124,334955235183479384412197493788886051025920726188098277010298119344702206943264873977963959763519051723833514657947421,334955235183479384412197493788886051025920726188098277010298119344702206943264873977963959769565009059541960777375518,334955235183479384412197493788886051025920726188098277010298119344702937872533068459234199843477536349865167758139167,492563259969057301261313654190952718892836616964079493322688831706305563048637961596571867245375759722799689982123808,4991221952192178136292062607241959140090953203858409479413898577328343376889258527324529436860004144546684705,7339764534966011364181544721815478775978228999397927317556850455923551782277409701283990823549714395031510818,60127351070441565095375214361112416957820571047084064039047439441654053937231133678731306352925541397664280715043,60127351070441565095375213863789180548033928891701815892251119269851757361617149790701734406703944211085842816804,492563259969057301261313756058169163074349060780726169513046746902445258123404227392850291871127356272792132456128293,40888090232358323292504576878526129275625088646008090455358657146204718211671287207212257474629157890049634836262,40888090232358323292504576878526129275625088646008090455358657146204718211671287126082619059284444288529912143655,40888090232358323292504576878526129275625088646008090455358657146570093621004012855633540267463515043443626843944,334955235183479384412197493788886051025920726188098277010298119341709051590011184801482813232162061435282211809107753,7339764534966011364181544661107075893924195533164742729321884623348338061898049662164853019208955482368745258,492563259969057305089069343282535754538829735792102166463820326795635662954807757880727254941056721447835944127405867,40888090232358323292504576878526129275625088646008090455358657146204718211671287126082619060022476194260092821292,60127351070441565095375201927606533067972667677562194160525515438447494176924849459405214019128366560217655254829,40888090232358323292504576878526129275625088646008090455358657145473788943476805855842545146757153965322931380014,60127351070441565095375214362569477912539557356165717337509403069844679940752387127638953862512731663090562735919,30830500683885788242436133569863472,3248500958310695756813893377841,4991221952192178136292062607241959140090953203858409479413898577328343376889258527324529436860019540393828146,895967350459718184104192470924741061520771679228227396399133163599235465929373071516472435976004354285363,4991221952192178136292062607241959140090953203858409479413898577328343376889258527324529436860004144278249268,29856964820279729855037263085739829,60127351070441565095375214361112424368514282167917411261182026886085951129066751687698024616788602220053394464566,334955235183479384412197493788886051025920726188098277010298119344702206943264873977963959769565009059537561388687159,4991221952192178136292062607241959140090953203858409479413898577328343376889258527324528698828102813486260024,40242836246231177039593454716755769,5659071313057112267145975206343078035110537401445006132593731840784090777176686332980787038036303665910271470309921103675,993848158881901505218739533760214541955515054213406525,33103031852387927499872723498966846,562243742636092905461618834520727387738508874318629031514059492818103127022681064462630766606816488038207,14274121330313343125339654678985121838117855040,4035078225666517423131953380574381014421905214039945956231980708773968590140141779976217861039262529067986261714464251714,204621648525601571581005268208812286973050129784643,1125543344016485207068989077390007457364146695949000516,11419359161535729169855591981099876800440966982,19536142123488637568854163474825897192799515070124296308570322241006699555851109937210672964181803781439216349294208207288763554837143369,12357666999157674860670981122335896033727665571046916567471775290808823004763929330662479530739689641583246198978253771546506784806117194,69453588596499881215566124341428342705994714713328934120200699560343350628005557247825192196895776589,460482200614497556283241154932762198423541539440760470702422054216033878941518,5308433183386240469683058155343,5516497791230301218431796682576,2313979915028008040275751801677381080555345,669741501215052879916647627000404743659346,7339764534966011364181543204046121174937819048351155879194793552405814269385399090436982079956300757318344531,7761149374248367142910912776146210475001093972,22124517204281469781004442167215627727972867925,195846304571209691234776208689040940844425784270678,153389335160046968559692872224091188746301950715850155126495464310292884898701310224173579006347321175,13732513044828362192295763604326799542092346161877555257176,357441889324419372432449575014699612762810625546349461996571031631969609594061345211910451635114968668557843961451521779236446041,1508504272358114607015500625285143558804646676153188057552706944813614426293589683507304673529637859138955108135310140389499947032410,492563259969057305089069343282535754524004728873018150219563309624759485047172802632382261722009551741942452585602913,2896598495838376544081034305819939920322405,25962752094399687247799226938990440,6770976878200473629302059621996378606149087635452995631434272632929580759019257996565723406239490669130391403,1104594173302399694053634821294227357238322121123405676,26043505326505768456881824881745774,40888090232358323292504576878526129275625088646008090455358657146204718211671287207212257473891125975522555830129,239227716360286374567162976408235977205071065991194068976652541736611714778830056923078516,1666420271831299984031542923605318670072530723911967003856163305221223815801599683453806452599,3149771915694152167133348530758018345630703160891919808191722285702776163390463864,10293784032306010218172667045053690932099330675496827527214271001728664010426012135844252559576426825067798393,29856964820279730287382827313307515,24989711411647998040291584386441085,10294460436039134626438640249222669798372118479799866539967025159571342860282716036204590975438862253570924429,26043871824465360187989563113119635,4852118226154953332878500465092136824382504341185873784834150791914178252604131903126489970005070487462351380978312781716,14318428742969498733456344230521538103790542753,7339764534966011364181544721815480585671456426646003911004559051874347148761841906115230183795113464384561065,13070103765463135331502226938910752933639117512372444569514,44707944967666228021535205388005717127244387056327190956407102355411575371321505127172308559730689914695090298335175915970476,249914984625687903787951015659667365814,249914984625687901721933693802707066807,48253119776417374699442676631240660780497593184317481514915756478221243555764658207763856377174538329727445344187,19489272455020297354764883190999156795403868521021625227339665913092970723516607799240,1377623212093755644253787288521707671560137,273049946046606499418350562427511319991076917115090155438689953018972763868033171751444430,719027515827671651470154538170527674737398192055012432366823275523143182340260598019984044626065196425190,270795052249618682536428412542060115249733435269099639084007326690605038456322503497177230298362562165887334190889179329291460607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1008157734634798399661935216350889481765220853123166993358765154829412644156365327330789972093378371565011473336140618263427076895895253115113400853653203992922389278364569722986950981018586517480692131361356944369109056924260761256520083962272171385883447254514437893697439786965862428747518791842233162945665074242309970490834781766276760473124411404508626655192893642733730056619580582839896970823192571094924094737755708209124999629747866779719455034468544545016744585183057481347068302585011081779769730751545580431998253704852656500830161458452746459163193741347206255458807263384412683177977512238293593717363142754919834124909871110868336930402828589598354626727236103575659376779467565808709039862104270575349427762074915660399814252528699353014894939043760847872833192481736060864385737222174345389679949652273599383517374423385735703198194404571378952317136699602430968350796226698102727215085596158677843044458414132788022727610464990870637081808445611653259757711213127103547178802945124159426965248710401292623607270007973819406574689916522182020497936787225121560442911396741732081292624686188163154818415627987623818636145324228222408551306749403522740590744130232001893068650330437135799442120493938977256430265085702779368400038050373385166662456129313693516383035332167346642308325360296540258960848534602422691250232683770122776255217590434881171374985820575765795397019887795674314023962913402539824983118645396218249804184009966290554359901908654739347346911296888393931287773452646041240959736106639744902133882512714557430309145127734255390865741238882720878660859396762298987859937023467942490532806956152514474157285091463005570154686545573068155452317967770081274798269362798187887278468292685319080636379748805872359864461308604974219014381236576671750822789137192463340376496742376917423532315449804595776801871599213155533185585876955443432623140302159711103646168903841109984695991751527782008214916825205819960075733881153540358481306504810793668491496309653330368092408291441189399903775234383441916935502342100503731349638466866580384398151654646277566367638827810294887160855866596208764760989990470968929361720431897307935307191071792700661795232110224282659809777160955393847264851421873291362673859378841112242408396075131653145355373428142224573780316999557731137979765781235962130636664910278010558572378044812897643135470026828976923289570625666606799512295362325249514549367905088695704704664522523606350202848576602155388472535963082295035207345646175882370178950857700424280591328879072682786457885657461678260816777273623805784969192294090195408775894098554985900390037378332746936906327280971754127430720178497395406639645708339785777502522475564933098220329352112406572863874842327393395038984093069353287624662954649680451604538929964304302660883769094237358178186531138303987374184935843594344517707198238780204179532519338113200763505676479260352959407104691825526060070663081255119945596709858965403271483655448717507325368343224029937994063397983676124555299345385811960385347114681348502660470615910574649192272614213108924730585292747720162624321722498550745959231463222508706200614953378794759428459384282741179748433488854494938382166009924016021614650973490129146544741542589860327075759987754563372947457523653762782612802369089318112381323415723119359768864522324555409132301)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [26936109630568790988305232090538231,43893263878561597967836410917658901,70273907754918480097305307291018520287070426561688445113199157821180036910274546908927146853174190359,24345929864197970880357369215449326990059121436931831124969825173573030156007755751718,21905774932366479032794878293680423,1595471651815824086181754016966977393485680878293197096,9101171472046386342139144923198873410116904405290215309434588265325418505064472397700096464531754610503819561,186099059659946522308851758686101840170,1307903432148435334002268692499354956400738160975375039012306594284499642070034311541761876268,1419778842146248548747670466486560413266062723989913342681152565408902690845200362537992145972096133605371391947406387857256253333806,397747367876048603838521652,389921396235507999697051637778137471070765438672757252362662751263080687345982,26692542433822621910448136922898752,84332220559477345015482390052606510844856890261838227745484024721766327013655947122408493166271265354781796344130,27098388730156734698179630943641924,6037057321083650745586596935499710785094186838919145671838239088222617354661412162492477190582291796796219719,1666420271831418570509558787220489611454201066795971514082880759564187631858084162549520277832,38182514126311107825754794935556073427227130455625737863704826354263452436615882057259009402809253028995132399947,1034939616673141378869012659488001989178161195311837986731628893143058761582753167846435561804,84328109949232791864889497945577640526099805243517115058107296650483535412670045136655780297652364075733014913360,1731605423074003546032451709069382973682820651343473882444330903851985165685092773559916044628,16054300282254186897544491262649993040557053857370885287004251451485357589044156603120345907732822,43567457720965612307584063237169497,5538120698924786493464882237057644898055757269871752398141943194816119640351429775996769003216486284003483727212987916698,26694107248068392664930370608079297,591079548519491505451093446919171581988705166723612537571803422645394610871021602851111863328406760607526495256158663,1480962036369759653480730837909009407910344,30507200263226756073479248824410570,736945473765094085154613883727992039196067726748874860777450276196774845367584326236563027241216044540369,568963797782527026916339064617956917627766035866941811538837337598528039549276209328142112923457188635091,150108459072872450551717314024153242815435902180886637374673531322587296744105745072678086160761496021,26693879583163208772990354654142955,72153265200133240411510430530303933191766614255985007839309011463312745182110844269909349327617023535102975648236,27188489101646654322854278121552692368572957854658829377921568797769811140813829092027289054709608733442201423164450292212217,264607350800983338311564435534757863135482088241081233571641984446828996379118251750302207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 665806596073283328163689344787791247421420779157159717509810782174436892612902925540419680667128841774876752314354173548713057603104816794056760535356112459906890214420661981440265180993765728154402170472797625913508657147707687372583471941898708981785101464350793838199697402527446614032975945739558271408592795843076671583420802376486531847013625730501656469946211656842786782487520567191288851024548028960647467402216486186831246018428795979590007773821564639247480826578151926263842132732376557157220631926487133169010918750743061790540123156137617704357560404385129647401895674045621933342837526694428716031189959803938133012772660724915107830626153997542656733153629418964628464537040611149156451815376770141443044310569712993028691484923198039921486156931516306129489258469696396437203872791338670111388727464207769566052298571396972622728864544217691942078509687468302417401718058259091437158774637861392859451814870473643428653798535603809200080526857229955916569676707455529788322341195505216425936977763590357909690554447551771820639000927863096864855820904814298631828271453696665578212186589736502329623739911706528532874985501978127287887644962566309400035878006207284448395797898159804761041092003308318447624660129689626766956410759230742356592972012377032439395995955594162665860642807835815524398518662589912614679154008344439282782274345564243455637206192382144555804252946255718965165281891042475827687952993856276932306579432393722769834380399795081844297806142075448888433503979026385297269383511719952150502224445086005987800018169107793028094185832485828663946674583916688510094973983799935447687254731811459967719156344310752559817115425372545881694334411039187239753755500002984257135405146184791221440352524910716053612498306469439082026707702486318085648085203224944831905722782029816183682082142769792332643860236949705475666874300313189408777845800797025452128276676154762685851470848122690047364067928843068324141003816306881042455087987743799088772317857385709442176090029873489261469467423124613872838115342526598933025698325796388033902547573587108777350215481629964913631382618184100918748319837556656093960217781016223173651181581654486140145391469946581252233152505212979990571657387355906160605100889733890283405926620120452250094633054582435393935770733232219184794173163291258820589187767863912422994275838710163551722880141877184041224843576635327366388567257321113992494253629297184229860479156836697611019759051397280594723591598944314815740064731639553075138632759533807855020700339224002215337128291620738641174302792471300400154950336760794492730336100147427071082773868084165928241825793714566456688350411667482814253001572506575974611352380853458897047013011412755607350838762174282960378471352161163737705125605553248578938647953073415573915814363981830443635162812059863679363290419007217259790034941161546076153856635461117516309941700260266052)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10981343295650096016445962842225909817160185080004853915832195821356398543232445809789941120606912,26692849500983608652017227460420452,689600648206190428340925032443687520599757000812697261361775124275482428691190350167029905436324641158054554365961087,10981343295650096016445962842225909817160185080004853915832195821356398533560301148902987239891914,3258558013679629223434634306508,405149979019727378940679717424013179867463347968267691303012120457706049932215774705362476517120723171419432815797247]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 579991424923851371415060721007220589528106483392974082070012640570524870519318228395777387794018957643917951887882874577318838643889506014725171016637711315212212081568543688115021841447799501959986107181761179349230751820885299050956426216060131425256909743578850253280335365280391942301013830801726210532789533239338434209580781634946143798783106380088039915751831779878162081801121519223715153407502450050320822867944052980884117686532952895984020954251624562124514892806034184060282326653289968347877474311589171493890318798005440999154786671769785911378466422604146368304530903972570722422611611860261372024046808816005900160541276308986807238307524914350054951342450166875122957134366214908351992825480969193738410568012916570373504498156172412455573895721508198213060306310287414739373925957286016536485449632825939564058460345906211369269843418155137303930770376213746944050125535372271312355809524266658231867181634074394955636211690878559319435835176946504641795867939769445117419470514387915624221289580818903193300925600059539688408438701679997562791990899702784918959091453514276320364333221401986946862133846373187268806033151956981186228747285001193351801195248169043160757253023908375428657262147005011834949621563949066546720415738597145430671398028640276340899431844212637953662292380623420475984150651407321670598548087861300735735008735294573795208344682365794141854874695374887165707933510328131664447773215780053177855120820487734132913198884105140490837595098333011146255018885430264008880583322578699197646253541519738836509876972741204970708100787934371547964165182864237884844467307912243726062648387268813297293149976156761658861536943172722326844650743868395439049533667993638936237599100781850831236272633386111549627877077517405809866325781967042745315878273468403255122856403564876136898788186036923102472458180650014458200151514750663940398671479999437307114205983098056159958102275609849376141625587622277182672094793876163774095828693237683092044351819186671022619479237113274678827182484951206128576592409500230726268697771747466809371984019192104717641459493999883278237298137588010117472184281012160772169599966929813080053928844869757219712814009200545059884527651037718972659790190707179888514207100286309862164604046395533672215007536948815443882119889550523796452922448883734915498296062616024287179136522215373042495150241230927911976298601267991180843462069216656468803074777428128353304027151319121295008978855032334368168997740395765134700436551612860600371847271894218627601213593022566311997063540240442664656854632393789992976884788198996020766722992161077501678739644081838071283287865684050108341282910718782515044671444862229410614046280217193088579150073882772262883967380605836134826860720213429306210678561073480037052488633572)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1340496007769787111382563823513905006977561655274030019022484841474169742866247698840696235160,38182514126311107825657016711247350054528023535642152726475974229651865471399382695642532815506215983770819995080,4660951431434461404498649617350303069206659365821987859645410549590650813017345564934436003222873839671289291,29856905399157844589162622336017869,402582038136814802204468688,568963797782527026918099682412093645287495830069684889798589451474198093354584039984535301078080670508513,14604533377207213079344666767697381,55468172856739037687974265836384225197644210028222740476102797487398436792947805162252729450438666940994589664744,3654492094032694470076228806121,281811183622982011441178789212788631018,4660951431434461404498649617350303069206834612058347051543011837075907890831604825056513017404909485002171884,69453588596499881215373420973871774929493588419438999670277328564922400529875352274954187308292744687,2562385147680690956769829042931435067037424874650582180912862001223322003219363273268943733728827336635268739344766182911]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3839023542084224103241012008944937227198036020211971575389864088796232417608269918409910702935639440970635464330872523518997711158637877694924093525146179043918575761920695135278495644800079811266150773651084624195879933359179282309402533058333310839593839731236659231699524727688212384029180638143348839171234712065771202045374546963432251393191854406520842457234403863099456322812847593486508915718618242078509241553959684894484603650518224543156053547927659443039311602549841353784305253655099113860248537297813832715925634617373549590350746676364178813076645722645946922543890180936908625059702410533546715658206226709600992888036894475518853244264036090842141741105991679882087641112341755119735940657003734446481603594075313652158021160715997551369323833020614310617072531576626236539575663442501553951704106449797255655379015776407302936194138776910460317822279815573022567497311439422007220096788396852411129301746783260559515450907562795031741911729360971902261544428045787946774522590849327484077400175452584389822087421068795749385627330004353730187318238489970142426826903731003162762767408611156003157209704884954386899422369584871945499865073397053636906438273187540768164903888409763390017617105496379958222046027555984323346124305322094683397763904488837138693820294385799625072877712971969069001176348670080423422955398102907765571026943721528420844753798607789879067372460285624575293993059483946305806714922793403065990823548003234908759001265239892174208079542609267098088927456880996012276688465131429221062751955293269629700946904761959101812104334002686423922277462524784692034889275904641175781503834026573475414771108875756278190107107640759231403586007111436661727657604578047797777941449529097122451477205146451962751784591645754835484834109751872467267530614487950864490881713551233671802672620563888437918868067453325800068310198660125533721884579350684982539765736104363196677699479172098272996492926098324163635933109115785832805268663963004623893594664569827694107910959589465495967082940563426531388958003737883443956993155225924771620090836176422214657145292196176480360099868037597189868673666323912943852156005920515602219815201287843593097286492297192419243756980743683802088557610867337603573992495601525044663472280289016243762456093458535243486963927414219935292364548358160297352853833778571896463720663163228177482815796066622185124025318732234041146625728604261164333561154096259114690557647293797001648666857977598877478843500031056553523872423297954397761407447665959298810970015734872170001385108543094174116369981835006567282696395794764120037291744358560645744434155237959638847559216219675330310274819856385361973846954404017570899910111121840145950571962866009760847435533647041223156777477936699507772898077230174719136992463664815652447586006254138346856196184480701)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69453588596499881215373420973871694046358158675163803393726780227021634173795862096636419451264280093,4660951431434461404498649617350303069206659365821987442791653637950086445483499724014828493801101437058524704,60127351070441565095375213863789180548033928824298656608321833112109634163740866064436305356418252065807284676129,2384766726459776394863787220715977226126466918553870358740151904732934045933461603931155889998939660261267773984146332676636723488299,106067228877151385419309299435674035805658289848732960367650349,44045416305797993596128118476388353884197277173905363279705631402944937348105764750962442989877492153388941314788987479631428,8478221264221176906173513302474572027143329916401831468960788601931351827854907089574602920273677,8444846466784791202663035467354180061399956649609559420580585310677956665433875260484642465654544,24130642357928786941123494534480147518530692883,69453588596499881215417894183721173095165264371650134563863339472849093051314397291630922941910329108,72151889094243591222169361981202754132044006993796075796581856758529704344704079817340788953534852430080226993941,3722383904491930824904034992885320748012082662736523228072549178526483538109195310041871734820021036817986326825298667289,898206274882684617225242969145448891022989600649368583274457698508438119639773468202412345395844676855579,4287430837427688395597220876651676885953676654461073398044396340812075164418985552727940635121298795028921881420537898781,4660951431434461404498649617350303069206659367468295935079487035240297117309575150050544537385505874044364579,14036408005470609760543359786657575,17200681789551288624370806341871424,8478221264221176906173513302474572027143329916401830487640872958819641744781764826630149732673345,8478221264221176906173513302474572027143329916401831112072627553418559738612704448222088482891626,60127351070441565095375214361112424368514282235320571147614999926334010768243885832161809825148817730058710001526,8478221264221176906173513302474572027143329916401830487548316155017146482719726933408708779157499,8478221264221176906173513302474572027143329916401830487531979942462152204934215992116226950277116,12163081962518817603467070861852439886625644943960474920959]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 964927633801536155251146221642285535181775477292601148892871317930211890967586350564300094164869752830367440857479341501817876541130534920179455263675486799079587824685819442743981684699216797896986939490402282061245232694077776017586926206925922077180558560559311563386599156133120424985930967751466610501698107534206900647680548946270676238717105392536912043747967109345155153338516000338942094700649839788473764359488152817020076061728578195593389017525375593654736949405673193810334794415238385039546535004711850823896569441842745322906620067807617643352687877969187227891029396756645895397469609244039349112589206016518397457484018986288490021873102144136627800955659550799085591001165990836235061787915907105926393813541143122236784902086239338282039480399357371112978947227756679464604696564934340926110331049610539598975229465094567379833845881280602030399630489505192294896967314279279656275506442303063950168718861092776633625385704807299038784758754551876315899526182611851577199396532125466133472364429961334336937693320069897114094147212792420355573386553782686159777925706940410223517555188623085249510723365595565523417665406247163100612031050263396357873041443471143662845651701015286738258804859355672072253798339297732031206805094967052926227231225690569474913477937658248175578240437813161490043784847362903039289331736947950807221472260698549268518633253180783134552739229387475696045894992694481883777435256837069547232125048694198740817408212561522452280878711057502514165607578425169596789171290870885874379733940534413689489914484530945450960324840344387344861886436818789051075660577981786140772509783416197415624532390816868105125394409484968268558128230688289830436105756737147861450862452955438219388266458579519886561199932695721365449837034715337348737732447383136025444828311027467037697510263773008632963044802014614438186001566658824577285864902975680163056301906509255839531705010835076537548894118290836425980809856413035006444896728016512597109754739625946342631674189815991086038305375839673521258789798162526669150860023812450934912572145382976936925855033204039297256169356216896632098531159767950311798298446056758663336271332683026519764643809750090664300836558767951898348247158203543162265382711889938144660545506821863282485657182894577618839461217538384721992972612747608202978156843020362129142780023493555080964384573915467623572775161163271778521002254803831212802076050392293433510319426239299690689546439914290105655922681683894723253256389134841434518973131779252010498170978735319362566168928128206965374157598725391965228874993621623828620855827970724872831600776739290806224558559683708862350447176744650725664987361567207094899732360808866567404647076825815198107846842272352601647159611211753245609379757890158690543284953788480080429875273253800304518199109966515199920487503174891640764)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1034939119167624134054383948055978030657144765185770323185056145320086939078883788100124911851,1959753452423465980456849467698187354147236472199693628455713332377499638079414052411778017521,32534797560062344927824392198826227,69453588596499881215373420973871694046360970914832944594646510940951314604232707973573821315804146152,10055266896298256033928755144120845581396933622921471293017890371883147813012315553526589113132165267563063785,8018640125299072531618347706824896510454012236191738383063604829256750551198286598043034687871355868625873388,5560009608957715924135478770273366121102494753745508604902642695212591522689533687606545338504743835966482928,2562385147680746007459128307810685897594269684130513306201828857773441918509049636517343346288154677456885590580493658609,69453588596499881215373421878939291711881059468931028562282377598454858255565616506281401252092946932,20991059129800220317786756751223649319445884191760749664154758222189738866744297437718676609379692146234829871397453615442422,492563259969057301261313756058169163074349060780726169514051181259821742462504888634773256117491484743210197728733688,40242836246231177039593453910534649,568963797782527026916339064617956917627766035866941826512652898155521507901014375842169734299892276374010,4660951431434461404498649617350303069206659367468295935013629579031261115736454864400539443663544043188627963,4660951431434461404498649617350303069206659367468295935013629579031261114406902350061965144032953826887707132,568963797782600362203451606851760140711364121052835573898184487067708051667940557796498429368668052892157,568963797782600369165976916588773130886715595108327335304570598230576095834436234300731387544135310354942,4660951431434461404498649617350303069206659365821987442791653638173110233681523387230033351026251802945366527]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 26587754468959614693379683852664332802245399845400331570368482265337387103637261351895140758637138088753084901367612437561277750486358003253943704321193425282833724302748339756489622617941881133695181934094836031344099758811187604179461897598096642454832963604701280031740219809261148816673641773602604475453859022652928462579720962832277828292666236782721117391482389652735743695063455434419004865201630540892561015338832844064112696153514350229825592012012849583582588952716769764713507410721162728572037502586477975196144066430160596762358854752413965571738506309853611103669913743247387392387134991198007199727058573580164664437489368133855258685147966426080598989871107365980498263018673222865244131242530594278627835542605709023767673070356965004700075720790571030502651988268132253160514031694770542498351160258275600175823935673799524107018050476010124155927998586079706822191521235889471393015863396349037584448608191327996081561329395151752590888752434591937786032724099941962139476236510856045062024380850049525049021518435288034137172514905973340706204000021181651415310566361831868523549055658007130192158860293327694227012108280938699090835951647906465040752491011007830499727235552154941468914972339173205471160336182838159158138215127950437386153646042450259290272860955642916544013933010716129799081043221116763097752480894039442425219133943154821641290292693726815487709844768190413581816060152235856650002065402331976468882425629141702414824071758583694012544919881596845098329327293223755062255282367741122507949897822421809582478057897875828717077759594126165314832738597498426023092151105152400800433043067668445809182483290405443306392531032128162801262115374985421133338555808144774715779467316978954087437474127085139305065825497685374554319945760253326613035817928531002404506063529207846304535711696178186916413366464796988162256475416125997036253327243552486042264081431054921673273033299197000395209889568135802525004403419303590088939837739628965701322378355816701230958994810893120083814260120975144785060291937149031649316218781311300173706813347508127305309506980015236920693817268814112289514283554846605955004197374928934283703360926198823680888710780436272585976988289836293365522039569695219018802376445433638505717708312043004236167886146011564472099767465371870199622795881889641793520868229104007350665480309326545229872529174831029306379322214179147594063553314775625146497227496569214754386943464878945370586387660227698475227732412921902272681229970236686681856353451589921810437156806739349022304277684304768468700779247435177727478441348382678035855698675131777924453638247977500124302195119201741494850604780857396419253200749849789306173220838920816443739737407585844979496795343358051715478980243405205123651084421492626778263468022943169956819138081828220744187875685135779595057314384233111170825689125977)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4660951431434461404498649617350303069206659365821987442791653637950086445483905570283354360465909975435291136,4660951431434461404498649617350303069206659365821987442791653637950086445483743311006525147102518397425003009,625545331550389955413564323731620633720086243151274172820517337650320764043736419684650866311731777100646345770904067,4660951431434461404498649617350303069206659367468295935013629579031261115736454943632329473400603660714617349,568963797782600369165976916615912122657594675708767982828169419498500726925932850949849023996765111691782,69453588596507838508884045126430147207086295258812884176210443750921952701106952328633574174381681159,8478221264222148255479008973000857566227770713927258171704531019016889232870984053303866634119688,4660951431434461404498649617350303069206659365821987442791653637950086445483905600018094557811299079407381001,4660951431434461404498649617350303069206659365821987320159082736656086282812343447112442826204064069921647114,4660951431434461404498649617350303069206659365821987442791650714812985532421398231048609939570002692937984523,4660951431434461404498649617350303069206659365821987442791653637816260194227234638418275372136042004803070476,4660951431434461404498649617350303069206659367468295935079487035240297117309575159954064851668548073237359117,4660951431434461404498649617350303069206659367468295935079487035240297117310305376221025398691743194230663694,9321347339181433207251296991460090735463749437777956699394907187744698786969333646344936147968605633103637008,4660951431434461404498649617350303069206659365821987442791653638173093897468805955430185676401482064334006801,536890516940001094749695944579511866769709068748390682532163072187713221421324063742003722759592558955190685182044690,79967838809714908204585534009100697411156446084596296945701533309166839334383728415331006398889873020003039685139,80569065710905009510925241041878767690164620817116826832430921384821011357386736136708207642875676687090694859284,79967838809714908204585534009100697411156446084596296945529854896108765846957396375181500699289175899114519505429,82372746414475313963949290152528879965589313190567480716134534980521671737673879343953871866761577828120631814679,9853439018091129740907002905282383454579670959502802649388220491343819193745171830405576780849363793259637272,9706655106667765164163910367983049890368690800196032657469014805623056129675508802689095593450315749320141337,9633263150956082875792364099333383108263200720542647661509411962762674597640677288830854999750791727350393370,9780047062379447452535456636632716672474180879849417653428617648483437661710340316547336187149839771289889307,9486479239532718299049271562034049544052220561235877669590206277041911533571014261114373812351743683410897436,9559871195244400587420817830683716326157710640889262665549809119902293065605845774972614406051267705380645405,4660951431434461404498649617350303069206659365821987859645410549590634476804628133134588328598104101328366110,568963797782527026916339064617956917627766035866990923239911961585376762532626997851126468633696906881567,568963797782527026916339064617956917627766036067907218629593454471589491423619183614441797789423646124576,568963797782527026916339064617956917627766035866941826512652987402062433647207409825855683344943601003041,4660951431434461404498649617350303069206659365821987442791653272797700900955793885850605997866970391320308258,2107400926288210616684438089060049638746917077968980239255469926013610661971319221436732422752725059043054907364693435870164040133155,312791155722740595307748865354413529030172291275300994719869500129617977333506220383680893570506967719698304799451685,38182514126311107825652937665333682742940953524813720729639268389605974610695780413701662810006496015677416122918,5406898473400187600187388515246660525406851676027462004009157894343152984559998862038687151735229742365396244779088587303,69453588596499881215373420973871694046358158675163803393102239579410515427772907916297666381473753640,4660951431434461404498649617350303069206659365821987442791652541823858447306716917519729823253645233485883945,38182514126311107825652937665333682742940953524813721131349226603914119034319039588188433211607054789520100796970,568963797782527026916339064617956917627766036067907218629593454471589491504659686718704459383395932285483,568963797782527026916339064617956917627766036067907218629593454471589491504748820820122659870583476562476,69453588596499881215373420973871694046358158675163803393102239579410515407968285877384689377895098925,4660951431434461404498649617350303069206659365821987442791653637905484955086682064723453710557221674413042222,8478221264222148255479008973000857566227770713927258171704531019016889232870984053303866634119727,4660951431434461404498649617350303069206659367468295935079487035240297117310143037706359607905714605983377968,6752628889272553057209173054833961910622715094147286570136914421734007200488235830552731501948398545305446961,568963797782527026916339064617956917627766035866941853451050720605017530940900501687619443790416141462066,568963797782527026916339064617956917627766035866941853451050720605017530940811367586201243303228597185075,568963797782527026916339064617956917627766036067907218629593454471589491099070919395072221879670046566964,568963797782527026916339064617956917627766035866941877396293546634530942708943163705519575752055095142965,568963797782527026916339064617956917627766035866941877396293546634530942952332075321824148117398128536118,4660951431434461404498649617350303069206659367468295984125330653655247963130372567816286112589032401380944439,2562385147680690956761078704983355629815171410127044569322963367773283963839454742498457416061198894048580391925610293816,79967838809714908204585534009100697411156446084596296945529875850753955691091505972556277120049131564407361481273,9780047062379447452535456636632716672474180879849417653428617648483437661710340316547336187275949358291462714,568963797782527026916339064617956917627766035866941877396293546634530942465465113151355510562871360727611,69453588596499881215373420973871694046358158675169790434559565623214936743461967655333272924998183484,69453588596499881215373420973871694046358158675163803393102239579410515328731658816113521545988647485,4660951431434461404498649617350303069206659365821987859630436734030077484665828909306648600733420873547098686,4660951431434461404498649617350303069206659365821987663471011522504255797829206548062797813234475599241783871,568963797782527026916339064617956917627766035866941811541760608547475082914091093484305350674006516279872,9706655106667765164163910367983049890368690800196032657469014805623056129675508802689096626612107862566087233,8478221264221662588255952540733127700751064834200597569994767984136576279768549327232565331995202,568963797782527026916339064617956917627766035866941877396293546634530941735278554333457029446118049688131,568963797782527026916339064617956917627766035866941811538837337598523386602224138198980867135582708542020,74556796699003996914803875210845356252067490803972139925559740043176548023971693138570897433055709488415395392069,69453588596499881215373420973871694046358158675169790434559565623214936743461967655423349315592104518,1110982845708787395280353782400166267545110215504456378478983742848547659749937418766740549462690258594375,4660951431434461404498649617350303069206659365821987442791653637905484955086438477731757057255804714046564936,641552095899173925782743774568128545946697445950790367282659821624887454770049664083145554114122866970671319181535817,4660951431434461404498649617350303069206659365821987442791653272530075622360708926810548878185049803284654666,72151925796941502209747649812722588246400897166598816422674812795036842137096462948750738988982746073318723529291,5406898473400187600187388515246660525406851676027462004009158296028624192730610122727194591258912895398486548395925285452,5648984399470835320785498522723306810559238166202633559448642106957333808536442463954923345678290702418207975597618080333,655096535529184528011964694602552913192193606325012864579186911828838170869690259964816944329152033661407770630531662,21156353386435636022554442261158260938446118583296228409341194418990534297213257627901200094909004330491803316856447708539471,463011755321761441852104374114352795892429877381493812072938662703113131537457713212771159816059448557061956350093904,568963797782527026916339064617956917627766035866941877396293546634530942384394899486149999842301495585361,568963797782527026916339064617956917627766035866941877396293546634530942708863931915489838692437569153618,76360514105272211354162266685118111656638324447642816556778869310606061124288563257671513801232865298161445481043,2562385147680690956761078704983355629815171410127044569322962965940669236675435228628769006621515383121121538352735169108,184143587934340161989196853672502875830645346210105964056726921974318167272166709046958875120549908393520854326676211370385582677,1408686132357721332476388239818949715762386397584622032688196825945860487697221821012013668663465801263387917668465867669251209407062,2562385147680690956761078704983355629815171410127044609779342431417566363736636073156968626090583780232637592338350320215,1508504272358114607015500625285143558804646676153188057552706944678811401948721839122517883921473121267552976537188268189152056552024,74556833401701907435163518433284933485209575397526997023444099235981695268337075072230957038069743161329393445465,72151925796941502209747649812722580835707185978362309314131772239010739527817444347754640463697369566878426573402,4660951431434461404498649617350303069206659365822389643247216245516442444229139364320698435286522511679924827,38182514126311107825652937665333682742940953524813724546190683294688883477394233350858042848261726006196029205084,4660951431434461404498649617350303069206659365821987859642417394326600104634986910963175928689211936115632733,312791155722740595307748865354413529030172291275300994719266334326835392394592346054033941312861072996503400625580638,568963797782527026916339064617956917627766035866941877396293546634530942222056384820359213813713248299615,568963797782527026916339064617956917627766035866941811542491626985974611587367418761543268912014553098848,76360514105272211354194859260739515308873714445820580507841545253670047822974327296248291347007080946338201971297,38182514126311107825652937665333682742940953524813724546215203222977362289795241173741526587020555077236983704162,655096535529184528011964694602552913192193606325012864579186911828838170869646701162745916686436351053969681381698147,38182514126311107825652937665333682742940953524813721131349223608931844132475837398041006696327657565866720078437,45397291991284083490558117891620677656897379180673569087249469271794173269091803823458415099611786196867543575142,4660951431434461404498649617350303069206659365821987442791653272574677112758013760085316968031763483441867367,9633263150956082875792364099333383108263200720542647661509411962762674597640677288830854999876901314351966824,173312846941680730296765991003408573850297464177972430558735912473496675428267151385158614186953401322552496723549552923165960809,4660951431434461404498649617350303069206659365821987859630437830334755005891789615932707883867043926877776490,568963797782527026916339064617956917627766036067907218629593454471589491423539951824412060729806120135275,38182514126314935581342033726039163156553251969350934567805899106394575189050072465239828584255693617332377201260,4660951431434461404498649617350303069206659365821987442791652541823858447306311071251203956588836695914424941,1408686132357721332476388239818949715762439362509542686441904737955106836164609546418642950727194890668827487849894030613653416421998,379113286967701953309609803129944967848968317799895134941241680992444918405957033097838116054349248815315897342062353797238336111,4660951431434461404511580628610641782268699693186418154658854661138774497889180342296180232126754385557564016,2085277791157123853890862561984434406756628742468273551493658627031931520657662860900565972280794678116765471841722096016867996052081,591068576128544786102252747268807868185496027473553546652921503396468882447770019863868509379194065899551571012856434,84326733843343142675548427404026419488608039264587382763820420851382308172398676228128696327429175652237548038771,55317535860920754644657545665199815971821282051254571582757789310474089268236268651431311596934049025849859091060,4660951431434461404498649617350303069206659365821987442791653637950086445483743311006525147102518397156567669,312791155722771953649452441759319371685984133255365163519273476482527952032929991156549810992396767361505408934062710,91052789640357092528911578717073463904852820890846369496710233471756593286525674973425003868643764856,5376637732641356640152358212449750230004550436267744540979691333367301922376191986200803854897594197651013569939131968121,2562385147680690956770102516123492545884396150777087054530612990414657346897840508989467780789847069165898303376694815354,40290121040363933248123,312791155722740595307748865354413529030184956476800055615235028195762446781973390466758381087845589208061086389086896,38182514126311107825652937665333682742942389141981979046240352964209957301060482502398879155484992949713299942160,32534797557643902398124904766778182,32535124385902204075546367847312267,898207642114713809036291180752727221885051401283057146967053592579145654373147875373951383059642674424729,2009098880077761702631933017050561378364358,7358117004203735523625297353007973093773181170580159530430095883477518556976740666564995991505935330269309903,2384667895700292102642279507481078884355953417373718946597592523547553202338958933715923444015001191238807572395392566911329433136080,493794873331195915546938867021080451932862434210564149583815191488303622958672834041480193893636220810101753404042232,10074257739271585001059620835884654071036063455756385264795473011931024376732896322657957554711665615530372095]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 595300238723630077039713415239489545425418394883575274937287759032698580681480292717245987556361080643292755095344119715532251432363840152225961880777001865450521082082992434446742523524693612645823438995264012074749415949521395656525933990462567970349952856743285818952358610063663141057717502286221601670316776568656986383115936262019123437005495218108694954091907800080064704156161617972982054788796666201790626560325036660358994879912786823835697593683277601190045771808850999749317050917573467577912736984557155666839751221507677579768407314380943729180554309909411694677723097325998992239176386789015174197088327573026760324477062213037317009752570254635036693990129856690140444188465151893708722516471321584428056443973984219266337380201866331420967594436029323780969428515416412618712914797028952095368795971317828732959983948812849268920633813601424138085742633627784243176651410968563882744572803498983633339145131769653038008987257119748016565097171773336978174153092542947765303251253160824059255203121377466798712797615792451582067866258651429541067976063433899035446066168261121590711806203843628235858098797770750411269269226718604432342230914817191261935459817334708160499556398552014434272964310134600093769971386710888697592404047562008654966181411280873337585798372189574257086604431328699579440898800129570953352689596319588216255878362865663937758262417962455385023028670947023445510328889807266490633314305624943297326401708393566992024924877533440261126873352358176350310511336567725789293793453355895646200092539723743034520562187883290953770484588516649544216855098481919050087443207407080482210159232353768599111389396376580108503432149680685476646483596499605425109912932742898225758921648861119721729672494930984526148049456185139286180810889814264700352520962101481850670362925323243679322620210899916220140765003840697899433325380506917907924618758634240979435999250487066924124644585071229711586456741585264836832583639346782904016501481695533456129427184320740851595154951953259564492858493698774462722907012788946550820759845548677953888623050829235282714993724689338383037861158373529150533973853265340268725700427934013898057430566940726214572784672997725517509456455390195487961807944902167904683181656079076383004537385927985821447354239879204922688375493342924930060668853261407263350524098522261726639063493538124720632962585168754196487772604210411432579218517556647238870935698258489025590073404394301234289169358499828928018029004291318372385932029498382482311080490570333253692900740471363521399264106070884048790661995839901996333851308512967392678781938687858127642434652454715489359029537877616144836892590816066332849937038809695984715132795917354410028039735589066799170158968216805714117099762635242141060576382244249214289040229509650756178302557308314475306173680473148728434443655992191809105396049392663185709183029875968187442702338169065811384219494279106135055791886881086390389257486654476163269533189853303391083271639105007289515136252895583817143626690828783899795014684763115097454691623320511637753659000831675231373278315182038419157954254773243515018051703396562143445899776900854145090565301114203689559349579693667387693858057893808424865043278448347525681845565465635433918070986394775108112745779171636582305644182736460022474060676319788956084827279018236975447877505009236388629350)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [74556833401701907435163515946547201216313555009896986132304347455686589705389358465147017274649441660327486925910,50056800475507368214185109128391701030499753141699935071833935288199659659121767381336187363636562622221037710567,38182514126311107825652937665333682742940953524813721131349226604644736026731905310621902462317325996104492363176,13384328711061119859140362261666655947092613051026144364434948829453095611561817914783935240449453,379117914359483485049967609636996479108462051779043082265931887126862958238038270609077878773063822584558207029340945166083665326,13384328711061119859140362261666655946088227667656088282055299359213357257630803159253185961504195,13384328711061119859140362261666655946088227667656088282022617630156395734735666428565773468413387,4660951431434461404498649617350303069206659365821987859672348947413083972827100032560950427744382104811711948,371894615992599208673709093883268255141955818814329998545299442782047433579601883540967667526683720431733412670320078,13384328711061119859140362261666655946088227667656088282098855502179237380954115109004452292570607,13384328711061119859140362261693622477585798275436344059383406043412560614765299389590134184848885,7689304186924161021059480151534936881433890171965141185925442632548342434825416977843061205043230641172026512455001831595667730819035527603066095824618834210303]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 22390714391021452935579915203527117111340835292600579281174426191361899776157601243099028278723961013689761046024851692672573037315432720331579486749811843690812955133044976893999615126244612852947133620906019502719732480013065890719033618254355628905807284562973305628174817813231263077949541431001526122592237278242233020899772748717554276685858585706989588399950569699671854306873540271735449024119988778657520952733920412781554652206839513904264855244189150890948431945424290474325668778613481207428357548435308754915756892226044222265461947192314535852560816134790764767829453860212362752330461375244650682567128523192274479030952170182816245091087661957293069993136485750257614907751010799117701923610532452574671947624062900607149387175500407851218542349642386424545915942901565596651703788930187025779581813012597315138806496539693771544125695577542582519438657077252782619643811218586749555224228529430529919399892293788198763874539061974116149491220936438361598417143121323620110550989486902156122808592750510258940695379378163898741621398600106422587740152890235687172360299665494927451431195879885970233901717286731924820154858105386394939570528196430448787365429697185110487865516198095503790441716037196428796666223583773382038067671335823123513710127036464124510935375279380717471777702079889535371111921197015358759762416552232414583926345551209322006390963580686283833697622396399202818568906063457162347910372245750326506665771375743187190407273537935925429741702812448699825576639509325799260195141517291479157698713204433651250326543709759431887040116095677652863023297287414109268262713830265493988370346312181125833131239366320345280911616451064980388041125239454891843254791399359225292218238832743586312681177680163435161214283930839899905533148998815011102341066801730809452383758728242927407980309821897213696154541412689666880077744463294968215752603810374837078418193098686883344006200208620525168261062698524748038904645312172697665393102439829235553297045393677574051844340514385304939395875438635042661677911353310118172360766007886297999062752480914231096782322260515009167950323962215679771406249905885014525979768579001905569426040169616301945058917839539584523904232135247558324837288943856906101057743603742217393657264256857367129679577363476264053100401617053255189874821341151025879136211447046170000704899927268477436563873399591244936259300812872881246777222439731461854605416258763752117014108305672290600485701071411102425695029574956188713371673634291037048801969077561764886350255513321867197585976078610336385094261394017750381409432059361912917920636370971324705618307917803058258546897904343502435831527013210800223283224076285048061795522263442029831450309924686134494288624466158544847115001426323128474954923574991988726808197018397626790526783034172581636956581764716406904958861505425878031833)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1633829188361953107805220002644855462168973103961924839114089066181200650032168184531105459735,8000292136371151959525461443204501462645217465661127235138237022063677860671552316958608276788344756407217689,38182514126311107825652937665333682742940953524813720126743205778686658817907686312639121816557425978934160371227,38182514126311107825652937665333682742940953524813721131349226602087197386165013879187544099275281821216299658781,21156353386435636022554442261158273175085139670162650214689442440611970286478809397326722746626909192479343363159341645540897,611520315015818252079571674483279344119874906657130348300172190395692298484303017580060374221495205998134,22149282682604647735483952634834488,38182514126311107825652937665333682742940953524813724546215203222977362278903546327044742154759924006615185993273,4660951431434461404498649617350303069206659365821987442791652541779256956909249824968132520043539972902465308,7405898504720869428901155157201012040266968443713717645148,9112354639219299694350318849327551716882818622942782742128534414511956273502240667648288845049728,27748455837439738582453207720734594,38182514126311107825652937665333682742940953524813721131349223610758631954377277370373522643011560230926678077315,2703951205853813563963840311248,46825127534053489530999169661581729926046918894320098128323556054891868120,336186848545617998698123087949058331991269613572885021176489119863137705324073890336332080682388060331892936643031003,41038396957655848619089518558542637005845274341613205250825933527589211398764070110027776171376284193070390554597,5009569941120098708384950692188558444128851567242665209584308981833907973109973217450680447509924336936005619,4660951431434461404498649617350308497181994814112307750509922307857804268067484115399402094639590693824212980,98212308040325248937625604968794892982784750618919912263032781060864956518935899724510930316199246597582617068703631339273858497964887350706799038803967]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1241341346209472837907078636383285595582263989537644996946342411264564279848568272353032123949417821169194680309389464535862010573064877270426590019909636254146490370993846334160434337338679313973055954148243197357018880416704721564469732929709641875123058505469969799184957889977286308201122620622213023334998897706014633557181594449047586200180815753134165742766431891312233530987428864601167563483969645034442348680394154962986421771256321934041737744676459039640608191377858569648167689035991502580876975389285681008619192287467601860320792303625450640968179975218544757822794631786818379133040097045720318117089849307485845383008467994858507242802981744379103829359991612916385250260160115251097030398477737440345478176236334251386680271191373366511709235326064157461324230425417331255172139648088078002989452695707690980071714275645264447057236786224724597391786189809834378855190827618909725170604942778026226454027166798914385568824093517606637883554201766120736917482636084718645540844780480665220046875569865606058802991801864651756904624759577854105490688772326231416977675387802188704292160182831710939138473180940070056771689562188233363582885578394879627895308208912897597596218143821528511127133745200205252486831228307741726404676338611047387013590721813197739407119892406053495743382659900939599464547791042134288007693224152162180679378487278550866318545970508175356477612013758877635620164936393988250675161477207242658168499583887082787600830402232222921319457804298422546993472780514167100677811609636634302371742037600972907960929167801333056627795332507265826369356784781871221728978229761406926210324406944298161455286749706537252128499879482410616239711012059875333125111479785248027189361001291145239103692909569765005529977595918875926567514957227560343169278880866533829940473451972522692650257755537627289897270804777294252258622244776346188627050039902976382852604526511451915261447382801556408338513138010247120091191615160926386133896096920139251884010242024182293107964353614921258409238250767698249929005088992836807881205588034288546299321043861495376696760491776532896542493988201968567882645614839753285953780236557725017814840178755804453767655960895753052854951235855859597126341046185896367545565378134157431819711674681177583606393257368312556646681799041984389897048032509749319605086481423798456630026073251299839953811927926683537482540827243025975857328644501394831628187567598935537134928559136621576094175063569651387101526661187389150159189328148803353552211485699887283138985310616688743715544541662528445525843350959777329587836206106289535788685865250120603351073654779628682402961139669072459719427654410936227651652830660752840524927981727766401056025125212744839596180739376463614682517204820610064454293937210575666163757270094271369173800535522736308289302770967140692172213876619536230626887586932655049075767823867167399810345024)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [45397291991284083490558117891620677656897379180673569087224937369788155213935912887336018124525247839685247610961,38182514126311107825652937665333682742940953524813721131349202656478906722556687625042233573303765913993843159444,1112347978420324669720497906412054652939797195183445158951237111146479037292753987748155732373,171958756391323404843309111306024135224900683298904070295785935364887831981835661973897279118928327207920481625196141928574464411,4660951431434928659831790801179043469018652084715649789198974569219540399595923915863951047879752726903632353,69453588596499881215373420973871694046358158675163795353861979687319749311375206254458077640592044515,4660951431434461404510088658901412423004828191882442794597331511843653511618643616846510827005164023045009895,312791155722740595308516530517203189326187100809157523411202438999560633822666461056782970897791034273369146460844529,568963797782527026916339064617956917627787429435055785795512974576566883855393132141536705391264371159539,38182514126314935581342030243258731512514557953944332544895201733645919451242715835315355193171189587411269169652,38182514126314935581342030243258724098200797877990603073117996669121175239069699466274940155147901167187173421557,47691973960089945383321610178698392448236665282416508167970687281660867093431764982521214462177172818659995852796295489541380212039826714403128419405868752267489791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1269255072309330315672184177673738881505205238747365674181017114302194077210444663669429011664435200447510354970542302019521982541465919551336119820710900465062842634057043015606748248528217518916357014544662560868141988398667372194435203343531588596006555392296244060465962519505066448490396558504984137388693426865499333207636105862239218465751699397687695153717771842502727845162001640095858053283176631585426459036468707758721178925108481430275946762871834752412845455535208462786839340997576735521660680567888473884675426172979927248597073304510323198343373797848183301936116220278292339365669525931136722542111290711891871756602490662567341630155472802489585647700345610159786708651222584774559069773658865403623924972153466286007142608935635045884718280678305975778358414160206139257556106683199357955486781032764434190756612819118543334815171580793538268057794077985194383771336714507473677688218394723726799594123596643967463174518265489966041051922648488824127740132836007844855930710546864471059388905162818744780398308844606892304958784887233959438513478521309663895457359980370636267266613711431315874197824979589491206657980035606894058494711939034144300039277609226548788850952455874192075140174202388009645481461075358794643243634456618276316663823389666186274451194576841391979478463940048988297293279362030307706599123673968151122382622701979338131879155539608396191138172788351014674334981737582858731224443271019025267503862972121742802288470901263756744581312900898740078250675779843942490638041415927748499436314173874384235236749576470507065358367235970246103581704114156125439264362306409077913716067267174650979130776153938088956201159036235443880269743827048201497068876418126543102939896527094857772604283394661516753040670017457844300619811835121957992081863644447608802168022174574997059786478398070088956088564831640694382616635467773395286205770601297320487839050102164851243242367825807515110703707942817804251264124150137614712273985253548772750253471736669672719963965936200750635457445264312194576750794722631660361975937221713911673149483000907914540613232170652829263050497387281170510433103507843579459710524932095998383920591162322086000013935162915755396313279807240517039198879265118455105970806571765655115484729845311620833431404275086028335480370260596892109122476771645618423175765465876386694890079084177444629741065218288373337668078725333876603770715811517191199090504126117812757604079296787301815311623078101414547971644583286959139336252742703116789059798939398678781819178725893148718766866655526341793308805024863805754330453329103545247738456667014937398278882677074045737840446428724971198254244805144914418843834255412752600737847039371757818751667197780231782765705407171278826096356332651510219228287994576)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [36666525482328886150163341348570981890814048893815522573243640348812620448,20991059129801272556704587347322145306150853612357545008636521590800122292063580411881669630804483268428161778321094428701355,591068576128544786102252747266818393114626522621766271984773012611475779746996225064222473827720895919038362644755183,1329276535265306152327059550466075348875365999661457566709667225522117941238996259643521891038769459022359104097491509582310199416779049537745660,8478221264221176906194320797842760698299086555274657607012304365852622713732898978497553882002210,38182514126311107825652937665333682742942389141980332737625408613571885538583780942696603043226112681223739519779,38182514126311107825754794437807863372259190928035492712003477203542463826068998898068948452984703179476818834212,4660951431434461404511083305374231996178711014832297176192745802010359280945541808154732633801695559705277221,38182514126311107825652937665333682742942389141980332737625408613571885538583780942696596997268776977176740344614,4660951431434461404498649617350303069206834612058146086135914137398911808908909508664001390125945854644826919,38182514126311107825652937665333682742942389141980332737625408613571885538583780942696603043226112685622859772712,38182514126311107825652937665333682742942389141980332737625408614302814806778262212936676955753403008829840536361,568963797782527026916339064617956917627787428229754160905262822399198520715584964169065292370650603828010,4660951431434461404511083305389057003097795031075348940790570429502894297157526060611994275462600046745334571,568963797782527026917856848800565429221034059427549957065592905846442659391274625302888298530513493275436,38182514126311107825754806373990510852319899908086163693079349373735979689094750171963685065910762709282577298221,2384782972571265384015008473698913734591546109060042328618402999001750129947009676153310941331433189465405778213181438718757098861358,4660951431434461404498649617350303069206834612058146086135913772023502476183423396185310747104307669710779183,4660951431434461404498649617350303069206834612058146086135913772023502476183342266546895402390706149988086576,4660951431434461404498649617350303069206834612058146086135914137398911808909071817468103581461461063702786865,568963797782527026916339064617956917627787428229754160905262911623962704612224397771837817674645672932146,4660951431434461404498649617350303069206834612058146086135913772023502476183342266546896140422611880168764211,568963797782527026916339064617956917627787428229754160905262911623962704612224397771837907766432113996596,312791155722740595308583276033029804136005637189723053924703741773376128187967450239920576876959867018506271635649333,4660951431434461404498649799505167155194425509205470418866567222943133990873306734519660478287762600119874358,4660951431434461404498649617350303069206834612058146086135913041094234281702072026472982875100382943007322935,20991059129800220317786756751223649319446673430644611812262324128471050699382516960574715196889535490969223770505428617769784,4660951431434461404511084762450011722084104112728647402754198620128897818410974968259503862652865473027355450,568963797782527026916339064617956917627787428229754160905262822399198520715584964169065292386046450971451,69453588596499881215558697363350272113480334367582439137523213718717457308693364121438667361507980092,43633043108258207213144215658087945389112759443026687723132908536091265841993280083622975232128878952078400942511601548899133,8478221264221176906173513302474572027143648687448414577622157669055439836861886316636279184405311,568963797782527026916339079442964388811083012656283234509266367661065902247704612922710003898560343552832,38182514126311107825652937665333682742942389141980332737625408613571885538583780942696603043226112681223471084353,312791155722751794579674319674960781739912744284217434075464179206680738827413367396996539047167449387555507046298434,568963797782527026916339064617956917627787428229754160905262822399198520715584964168327260469319543403331,38182514126311107825754794437807863372259190928035493716339760853183772721149201466969276998452565525685904454468,568963797782527026917856848802375122448461307504315044274765836193945278690520291170813842711267409769285,4660951431434461404498649617350303069206834612058146086135913772023502476183423396185310009072393142631772998,291097155236852063310825191188007897474562322528766812595889815350550966530347601321650561924331151061850559372669621286054507335,38182514126311107825754806373990510852319899908086164697513706750220318789755992094927931430039233127347849900872,4660951431434461404511083305396467696808983267582457508351055109459725309909679491115466498738932441174618953,523346077309990488145906756129941159286240380737851701831353034362702650223020401858633985331602149505136253273748298,568963797782527026916339064617956917627766035866941826512653031959992699490599493582346034998596467798860,9559871195244400640384750411680205745851704094854990884701000554106659680393687580437235951317053372750738254,3683341862899705142987009024722515616432757794164422834090863416241394914849731407,408833996801719032935220693976655326910445235884617309460263175767460675932292119638600572626962823957060375902532433,4660951431434461404498649617350303069206659365821987442791653272797700900955793836308825171955496888962233170,1113222590450965192528264186870728125398333777117758966910477285946655762709446508009408053306087218197456,1113222590450965192528264186870728125398325549193041690386288108441382584452155704124025938353432765248484,31414712696427199118844780855069176092287657474159141417448712000563590584649869325853924731970000264894551665704264226990808819460729988435592438137836346665943322910502532095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12841119164371378991620737035402438235557669106021645679907224158632742637346952502828329058149456163645131663080720864927892851168253820241900052279286358816015380956463584227114053658349405838068061991444935772993647507034428206977481148322927496672840797428931645572479506809286618455832816731422762758177364298625778634894084752256429543567061615264227382797055261568917796345894811752541637547788811326982799086619875470445332148647665258558758642748775590819398788026455568985546937706105970299650906264967798580744983665153588744566642842457338741101914246171446329046226844037941108274222013118965320064743846742765267057134244836749425884785295303801665197471499457056352264313821566594907114869215883534684213475585394474194796839829778152630364213225530082278617364373360059764691971315803349763908423884858994476744971427128816302829100984714276823297706243999196201082214285776103822123961948427841537584581824074642514876733962548971102125363370188057674463253009286152856098184821380605113773657159408077546346448386575978634332428856275367623690561682492418962664788684750067261584259366866853287002313076598305139435539452873253395420346304056905959078332888676318669910605281887537857746085347213153910361763076207271908959667365961378638389018674270519501175590931509694085926928163718434942463192010912208220737997305216136654019917614611501721218066174024644513236919975756510114401864997682857603901885386154373014145599453051806548771551305292702466308975757104928933049168738853278070566045346662841144471815909708600028052777186746242997035125673524352343709869280735703719031236364059842146514136048101666278211739853670149909237217322381944717387533865922942469032208416723276009332937044808368469551333657433026731123562556534366548456878734926415511335907196268893602175705723299330536233480291631305545284195529121825922616286201333091261001173787076666890940862317801543470369879908194590374446453310492490087658293952279393985204488627628463264262652519111557844782846215939712795703132413284642904824167033632064484552516179798639825694525177781356444895576108330434714341873542476096883972782527938685184230947456523839743422792625291721011793964467130028369158182699689656704321209987038934298168589996482003779881077170270939975394914356113136835836514262979559093317016499664333819395683602451506446962907177761820028679474171567023979034645025743380687797136448341193925622945381888445711144766891352545362029230282197191381107946084677986229381798156916445525163087213226847993864055388775602518226465535779652286981695844449260056715186209095697776883150665056208865474729498859825342721192964761018969397119629191782727768741577831923683235474507487547293270594442743487975953459963121859253357949485397356788986078507706397412199029003934675480890044528282621974633772352703895657512444500461037394623976273598150700887020527594705591752732648142017367026618024155997532596749659949669088383610285282474574422693009218983058441691280484842197174030252128788339870024599100)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38182514126311107825754794437747154969376584727880177252324798237177482682077819688220857816993409118646273422426,312791155722747315363663123512046618358675498551088050073465436739922109192993762737291937847907905430549533586207839,568963797782527026916339064617956917627766035866941826512652987358502302023506941985042824893335615943778,43962784309699212521259129062884257504218726588534828127295053595549627042572690230785044626020997146831162565857376492172395,14185323849531461243790021247618233515562376051079822543712842820110016901290078750829725601609112,10889951694356401926942804501054066285919065158442361957652403778774449260207174808505796224706370159230893338423854030226969530109944970194428114330,38483182627597918534445902151907823842865621331595244578180417009135232796099722239306613181487199410116198774171,38483182627597918534445902152211380694041950727230481922900694396816676845022076079899793332570116593611069044124,522115065284854447481231727227065497795488553369604791310832719190463644280760384527297800829341469110892466293290397,522115065284854447481231719078424269221134421653666655425173254144489613466218034265295539434923110560533108184167838,573444107586114384746689066712604948804662597788010741697101400772598997316441075389299835643674109261215,573444107586114384747114025532778554043335389536984193765272852241790978312510026270636042753349683099040,69453588596506843862411238217905596774048876070209168589148770506891644577589857825312799973129172385,4697654129345449039846368804218888195908564981291047711854635663251975098944642919296033343645452283649570210,4697654129345449039848358340012976541378272812352069444513559972830908410426105256378111426270401937147016611,4697654129345449039847860773928117555835071574540319320302614620944539266877765856595509700220830311547778468,4697654129345449039847860773928117555835031128035488174416842668285360592661802305284401114794974606616802725,568963797782584067407610640192429036134528270475810443835750638108532745364679278262845790775886255076774,4660951431434928680203146364641655053823971426433949827495442858104730733562709259236428329611779369651516839,4697654129345449039843882066486619299888177351280156572102855368146412151228035835356269923343951281743050152,38483182627597918534437749531971815421978944172801780419418522629632435266170158684302601294564042207567085155753,38182514126311107825652937665333682742940953524813721131349226600990803500218474951816509287715326545553801721259,35536035482933210247613209135589637790457851272281932646247596167375796911626141399182909309960306552899623242769346422125996,38182514126311107825652937665333682742942389303746595562816089493978251527644006038251264700861078231569917916589,1419778842146248549981087546035918849266717684193619364541114213153963361891090857684106398467567623923420789495961388475976201123250,4660951431434461404511083305374231995626544329040629465880092606345476437560331756729059666335623071949501875,38182514126311107825754794437747154969377026466627711882730920943485014393667688033512901165372350934422097343925,281811183563557262187635827373723891126,271180767438244250514356252310957209016,350923655655844257118882007346565789113,46276480200465082709339748291185178805619864077730351113018589025865957588345151010255274139852028658635199795297026582885819,86755041277047663859065904820082113835790508405855767192703817005891335568156417454523972454766438740524887932735436719025845281170789822711029892756927,72151925796941502209804687815434979385830324675889123279686037593145366044234609436860340124306953653537692825024,1644360050101547447591815208231366616724929,315254232085282148634114076759484411811708152983246034793613890127355650112076366675130596997251670645721588668937666,3046560694211372717455024897091733546122902067726991348083094642208582822646939221124917415942762303230963462625894184389,2562385147680690956767640790950502772499615687371088604932011529393082256952451410160959522303546834382868562821783860681,379773847114251171368630918273404210782758540557958542729040209676625237700697107119628236860229238213645328315703479151397811658,8478221264222026912781995866318974597922556269311478039067885325121677286436880818841136721409483,69453588596506843862411221933538714418041604267503229632529161770836560816283073814478970139139225036,69453588596499881215373427306693474701204290330932245375786478837055739642978294217748711613711627753,4660951431434461404498650042338778683410559379072914417766943955571615155668137765573831984181427807346341369,2661987665222639078233290750251782365580334530393055966860650162539192980470534095940880026368837385738552618571351218861868201391615]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 48973882310757206458725263017773155613341876720441097995407847879975733921623132608231674122520132262085194927427725560176362790381317250779494051321798997643605951868767171448811515588405688520988146524937643271550834837155854837598470348809867584890111461866088238088328521798421080500846584174147542411965365244706207637051486204204449264435334127547976874259910813556744013658875515707495866916239181417916497489033269405550776116554633839686665184098269774268360189672483918335781902027698857743630757149733922916931378876625120831758382431627010705505212999139197372807072423550088848879965756859611260455784885641556941336368572492817585949459656946034366977899416635791104548164420265342525030621938866792527357737286892189471009656021748571415278039092778114701636420591304728129645065424583148168039342372832725585095203649122358731889932905884787938674508115892574418968158232731256390194761077273557000424270781858606903515830980542457114609266688906844617455119930168768378797434075411627803921647716117174949726564168674935887413560147456579255650544156670690444480918571405518235313113109428193004994225895619932005153649094517003501306240062765982896019166988194477410527248448552144900616796956042851681977805269972344753482390459517033454594500763727192654351742871251823214589963187379309108045649238811120629416890467625647436143247491833402566048322238817461617984961268296465980694041786285016088707523375328721188688034044921483634439661153841449098612871695511223408518092507676034627932414885576073303622591239345029810984252976092834256583736446285722289060829081336283193830438428641562461054653937346583679827084617515370755330878922662940308015244410809184299248913719595739082445916681016956632475309669710890930896898248500761287234526237101302759672673169115733583557536254316748607519064029332852314109219969281740845545291824567739392616362097223218710554788537293978311834036332515072929888478847142825755034685754529733378165899746320899363402507971688573773531023039556252167334843196299477127561456809821123505584325514964418104494768205877158419890253875017323136760608047672724717747928137929871104066026337635237115930917441260428937277458800467407199325424006664767822412212130028967417416078797099819963453434623886858852734070670631249523932667586158168096887486480926181926218380655099261250199174101469685238886794811514282421403272447682599187717917366634734229232125418103135537114115977566773242223050578832600701354683897482769093293218534448934268226759426479507647264060715224176497226551434750497635499708431932382314572771866365266304506723766781721024007949643454824947673406962296429008414714795980831262013612324202196337949098260900775912666687908014374153259366115815322404735633845443286068007399077463457873084587907209440129931640407367080731605607573393051928814556049658235113967871438066635811096085103048311045230875844675251867209962711612143450060160415311252777671250668421572)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [568963797782527026917856848802375122448453079579597767750576658688672100433229487285431727758612956821237,8478221264221176906173514075524105798486851847037627609272697532891189070708591198055510273275702,38133128897534620452414878149982008,2562385147680746007459128307810685897594269684130181981909285515886250168485473490100334099149456683516099020222799918907,3349168101799682317805327925056760438050367384127250346088047980483614408958694182066203969854347080558760813198802270018,5406898473400187600187388515246660525406851676027462004009157492608641919812429976548164066444579111814647799080879765316,4660951431434461404498649617350303069206834612058146086135914137398911808909152947106518926175062582888609606,44461270403222268818911317964830535,27098557110553226147544162929948490,19807763923187645559419802824101306178120438774340864646764225443749721955032801047204849594101967860421721921866265388240873836677019471,35534320707623543086454578065477156990206513576009579000935281165469596774864598059591751284400303700178605309918733867792212,568963797782584064920872922766632338278900449635841124505387047213716318973501184458835715567694351808341,38483182627597918534401081887201368814127229682024431991806161858692896342040080567628089347617024522768412161888,26652849173715250738604215743123257965058535063920334919888707168013253582054971684706,3105563370262254323459022749466088210598964153541796592029773897482299416648148955861197255012355610962704913790339982819615897139044,35536035482933210247613209135589637790457851272282837492854570627700341572941044031376996097968704588805851529768344002770789,4660951431434928659831789404811666624615193175357216643576207743328175730925837484360495937770912002324150233,4697654129345449019473522303186222599249940060200927800895652626364359348443403962689656604952899830325295069,774433391207141169683821638975398220361915642399717472063260651468828396749170411814984448833694024799292197079374848320678143179195320291669984,154207648806957196789066662387542931425,4660951431434928659831790436928626176694451287315336958164291151028367040074842183671862887243824980646017018,568963797782584064920872952409407183031846478069669995754619959303804575591569306071605816729486095398908,49044064797174344529074978906285984321797742891809586741176703120139396984156047667844876042781780057462002018201691526128508776484007579845957663623125247618824191]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 26825475667213679188356753946245726487429513033866171443698934228836893758479016186400279508923321086894878978154924792115474834438600139824390704723146358547925825983233530179910405667638916940700790253490120920471386657082197633551732543999505594706480867689014283264263401673845901429612483195784267676229523880569573275575135243374817506974971349684483473225002623014812937491337071276746094966370148333279275382051420904286996449218529017673046268443476769490094232180292250827342037977645163790807671261856560769794317381289467633132640077561809964754954260539566568346594393022557734185241143842584573731199823745276370008434525318643466604863463628058308267671246750778607596767462038088778619206262112332995222022968344894489489873817559680513939405098420147932766365438527574662325240931938531879097196126794218487783952778564025219048358160100457118544265465245213202895654862445650876700441688561803185804487531347760118910297230060066263243557053231730100804902612542548200365020408426284510432595282492655797085426909273271502776464479147652844090949963303540185165811833247838919260124851352569125037030895721524831560283350908696271716681612917493312373895670808203698692776834446604323942890916774001927161536028797462643894484492174506896654249583429858174997834432922735957022543853503121369536365440421312896367830245242690749835524176113588923281960066336992757234976129714983532557781993461586671028078856428628602650586037289548617169530304918036821362293919071149414825031546606811658210755844099218134159610685872222561423899277688129376927556855433561674759933299611315221709292246654626523548037632951967960729748360746936318759689604975996275629104858837991463554528536111348953083369494184559402833706793591628054381136647391095856910938109972585979400213262159657980423192722520854571441532446886797579032964546103402334180987654664042982428782587503301100351677205109909880798077656599771167382486256872848530324816067573628782780595452075358030838898723894434910481252466454052006764884562519495129233581312787309429045927130503735885833803182380029530292200977825168824165895421088519358062687946654671359353584838142022447792142080000694050878547010736665949295253878010692230843976372557751009525628514692914377088661742656137390095805517839368240105145032832731328772335524741901311688736050749340110773686051909561073379084970332747908721920287439418177139056243490369054883575804201359782609991915194536450115161946818530078163276221963203430923901515339581914737496286850784305018264458479931201134832025220037041661953184586553857940141455837238852539240367587455306304343120266885491574538180303522791655486993611977029435091433893236542123818370806346941984728817271838605182564600298785697184334277312498342814856133417855866315725786299578663951881593979036757381501050973379365965399460)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [568963797782584064920872730086786816900244227358304433255276272521445185392316651513725053695759118088208,3046560694211372717455025731498336597868597525673673319222088025471963593786706495999904084582781502178858255186831456418,69453588596506843862411221933538714418041604046811897664837311098831623624246427212351174368326433093,69453588596506843862411221933538714418041604390102872901800270439504322988316271722819372238801844643,95279745227670061968104787649256400582951455337111843446974115635569230299909706065963171922039042280863792826686108366670900871402855971327]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7963982616095080765558356686709448987214498086595747027396666243349443002952617268756244604703918860026610183339043379608158914943107439164034201832667655550881494888611022635456650110495281196072087326724160602043212398522879230444952689090067354311756220326784537978770563038827427598678638103346959342516757910860963152778620041377725458338854171560438981852025132480115291665159967932640885589127499826166272659805755989285016418078097287156774780308400483539205272521042829343404595972499564516312493041223511823024700486910609274095912374150515977167841376163832788173652327895389321130673174336272778105925864142016650892880153119050940968570609503234469141653368774666525773880969323523937640476458208475350297261367813053067352087573088896664870558205345658203105930689617102588220871750249430939827149914953722274793003667844971356043151579045888262607323457497887315217587626050071740888752836266293617276458401235405347863115848284868408397685371491531422342505375137228156174895411806077666383600310822404575608427870340499897276846329127606177047706021737117036107339594880265216805895793388235976520482154473684687387904256611333673021231215240767744324859745558019642542429836924110088241501874267934861144371892580586133607673137375885781487583366024114641811765476864009431640677363325723581705414458568525206273134442635708654344076111318141336129073897532624512598740068437675384739435061493457673822260562937597982420372998384420609779727750812539600288554004691926393120976295202341403982844598831324107374637278719867958544426918837351736506759005246490874096611807261486169822522545474613907128037004843556417350794247631967920946091678449802020911231403903018074457799448741639644038343622172152958223225981997921543986985644645589054489869537272822084372682180518702502797364374610431871903609779150388539713622469100639361148738350378244516076668117791902608237264990389903880256684073589783541784790491768544973251084515950360335352977284873945175241685541551365347568580530202571442029526314818760840193452206550235126316517189116409343967904360035391008059308039509740235444983793512653415114049075171871172685701860667354910133473718049192992615666780420783386690398190072313467108457877279789145805213488553801125119992974636915610290828470521907553608883746357825912633382328051807783745136319562744932650600275350384635768984994553958920173531040829445386309332663968398613876384925179439803317873255844074717004664625781880917528916863859373828640289945530298516701590365038449087507247934741690768458265750805884609055429433965715333902272532753526574888514703297676859283309204868595575671748200204661171168034141233013710237808963115953359487043059340467941357310574017090114536911768419348)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [8478221264222026838673244864933925099858594243995592976544916812505372909942424389246927383935527,581529036347038422503897642,568963797782527026916339064617956917627787428229754160905262911623962704612234301292152172794232797510204,12316335193100664817942851408581879888786875406477761897125334698268127518063794833992971249105469,976598161178119135684260430078673611474333452671169291104061057041968581211690808881060941818572889504321,4660951431434461404511083305389057003097781551102015389990601749849572521075741676444729943076185449877846594,38483182627597918534445900162614878182008035937622960517831584207830808422343926058772952116336870204645421726275,76360477402574300833802624954041100360196842729792622377651579102530369555157641399977073564899379481619655146052,4753999269073766559479314790981,69453588596499881215558697363571181939508432565826962496989589157319414077764904434665131543168662086,656327848222821855487348414605682401123602348177214909787559977217687857481678401405658205336729486433466886949812808,46276480200465082874482848186467041020555010444927707268232181876984949130928482829241668381347790907011748589713231920085577,379097091096466592219118987971934596020381366399145091800399054061928512365849449116479067579504220652980686316702206991175629386,397158401812840261910975772506135998816284516576738287243343687961706386176587,5229161496000262736144474487372,4660951431434928659831790983304252115180752483413998252278981450971579955009502485964595968402490189253032527,4660951431434461404498649617350303069206834612058146086135913772023502476183423396185310009072412933841074768,312791155722740595307748865354413529030172291275274031481992343012087091304742578430905926736358866788579672559041109,249914985665564791228554267444007189079,69453588596506843862411245454911174106311090043395731632098279163482833337730452253527275812750998105,69453588596499881215566108057061460349987443033222638432896931667068759072515082228253590360443435610,69453588596499881215669886718144738348553108768973203810877150918673275973520061190708820010502044251,568963797782575916776967584836762379984169753841383728286738938676400370431454322053671648359366378240605,72151889094243591222169360986495572909588668649565346318351941591784782804115482723531321371373633121445864389214,4595523598869589429798723435104,4697654129345449039846368804218866483787499626087115208567442822159447383038881403228509346368939126901815905,4660951431434461404511083305374231996178711014830890982792401832262949203433382982900908338947746359555504738,4697654129345449039847860773928095843713965772831556014378719062110186453344050115741682283166826237496769125,72151925796941502209747649812722402970011418655926628418311473291143059898393871512049956948215296768356647025254,568963797782584064920872730081358841807419002599405592510793886784605308458679505055491520550241591999079,529528192921477708929973976844394041547494025719579373974865494074450181560951321092138933885505735122321748528478824,4660951431434461404511083305374231995626544333977143137843710732810383985232383271677267263236362661726894699,1408686132357862551735535121376515363942640919457551092277152519884296748761565563283738979948234895338825992973482408989440394508924,114580359883469021430449081763629570903017560077049851296860831973628072501074412718920797203207491220562972833221929511095526470328463329356174592162431,43962784309699212521259129062884257504218726588534828127295061823072340055888942178491180739257648643363641530675754245929601,164838389302217861320917777470398577287,29856964820279139505201301306129039,18418250380649432011517205115320978,1077386674576120325159345110375300637068213491799717468609988655173722091736068757363488430713299076758163,1841224635652612390164910327382313603217019118732841109969922522709125684434195101807145733804841612474731841837744355144652954909335,3349168101799682317805327925056760438050367372366674517205769767882206963064043712640611783965545059086691160954582973081,20991059129800220317786756751223649319445884191760751541591550561115436934009426450075584486171318465363933716173420704676507,34401264517302033945717974477585053,27602133257687090378959919135265282646382018415826469332099336905540183228846115199980322595169867701242996840096166119062184,312791155722771952282353838419480380509020152432072544028497290716386949917725039104270301741070030588111561198516906,140912771868642811287901126135428266667,171958756391323404843309111306024135224907148743840659968482562725398391221290979731351169214356570714524111697797234385481743026,3105733954598182966162645866833354117604793823075424244126280408358463364174798533722087990675760435667490400391264639165157850856115,3644777174116057513158075005623,11062432868255598317423540472862642655735331513,568963797782527026916339079442964388811083011852716120691072407734667945350886752106766970670660693637820,14185323849531461140038495401480237989064241863539833070823551587241834762706441321544154783791805,1841224635652612390164910327382313603217019118732841109983494006580628743932879393422464032482414878812605463853738684604196356995777,27436385089942997547461246362064981508508609610770434835153325260034368053580558559568604269773395114505962332362782284036804,291121297052634362819298826292182235860,195416880732117629594675019385845955285,38182514126311107825652937665333719798221190328969871675338114585048001105223990402347724331283188181423408397015,33270065087860797223426035939384779379752393280106608361537229058917620377031436843736,60669120781149981170811729344143767280217530247545805279967963,254550014976578817122559438785198710013160150364324581041802617744353309654420071365899624893612595749779735304075540956276964068,91599602321552845510004704273852869246191113248569672605816676123359081536325518954230882162899532517,135077085145853037946066504217591387967142476936728597751683132776444737122839870321920624658828507892,312791155722769712537611640240931413092546629636033577475760752313153197826260598664780657360085419759685287326890742,568963797782527026916339064617956917627766035866941877396293546634530942222086101427849748517703538293495,1756049854790017359162594760083899101130398950574208496262911845522487605678511387447084727032,1350356085082579641057963212119754222812009,69453588596499881215373420973871694046360970914832944594245097527377763387670557196726818532524931962,568963797782527026916339064617956917627789073734311482118979422158098987118396937806302540845878786243582,2896650344816870323243546044416414358551551]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1295963587463224246870888185102701266756440421501205657577718686504174275826968542914873828012683251830281117258846169529934701399991535138713842582056214315634232633364814895835692743621151819544187417929090811919393411291594840431529112934213528873767104149463589095250588502022936901476990777407918811273755926282368113761235468254792509663930819801239014080926913355245755019569608919082436308757471280872727648118339259738689874829983719393791026079490258769900901764736943869968280109455625393855393947991363935448494761763027798019804680047007280613962057970156515014223156796604615718194882642558460193018251147453442458753503396737135550858903090664635033983916125902265059191787481027228472187396881834692481450034112140853255507620418622801629765104023837933710714451251553734547875613480504193355394590935388302285789723411089307253294138721706755825240969795063261599687549288743156140476168770070321154361647082697096318572018568717342222331110552107818983656779013520638365978240923622682169050566569257341049522483930057031958604813132477604581492676370163980377632038249117328783511329474933864105884249635249632304349168777091240897521749962458827416890500121271836958568234308588342287825998427464243505810752090695667507384571458216095260476716236018988673235997876510765852567651741686395863328923890777864231446094763104943228117547289712377194586298776113095094760068336708483517716520598059378164273591300808934967355569226229880165034468563656898862067822125065074071993161471614772807628420245604917872461810475448854952126808099755644863880959207378356077962674006660607960511067349537320370538330225028072887520693928832698085044305467597921107190261247216261470024867525151688230705502759605877474438882385273228149003336688277597368836465874711771232918370011358301475066067473780498306282535383254961965996933192197421914654156256833870606335066109033400962136911383408902706738458663564877638107728534965898336788915915096493709239267317641056277682506739190752537433161545245540722568628497933598915438739225706687043675720556703676191747736771095024712426731124205488223032672299126721644149439270372768337087486203004905943192743477285960565403073085383773708628982332590652734205120533942933054259254281543672421849222206465989323543817558896039597528964628816971980768620365150197492235389621400418063432783576971952842977131845442044094302071314517848649068480998997421321794893519363030002139579454903995948532214270393050928319596449071281624032423054314886061127074086831667594282062722027366473233904826555721610094881289669741828310908676828124336445532910117370365624212974942419224769056851156569865327464528338276439947191317379444057585604743079498472353318132592915278938267638153556592592469725269996644377764435621851090740840754396536486312485294700192392851812424773727589701424226680491564612062610451397414995373967678282860456127893984178608396976601712433167989314396937110775960668735375879293910179826174696845906348848391096094766864048984965874710306372565722887211450777731334973466731835652857850358353077680889463377526911613012544735915611414027984949009625)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3105733954598182966162645793434678624716388328009703047996718876768260109069739019863777222414300938019569722367577067960900522196004,312791155722771952282353919900919433888463603722066784295439814587056528828621116502562804515071300439310593329052843,1034939119167624134054383948055978030657186670822396048809068774732406523658303737359233039627,26167181950658818322581479560630304685900296715219284982402850519854745165475869375852,69453588596502865276519943640401471360056429480091094015229518903518548695875175788626131267361029581,69453588596506346539174812146896559035793457225971797208285100337540631943713427905105219000989761004,27601649082140559954086760424770965096608492387479059564079021793941825333795257331535291369201294132718772918406419029540351]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 20741718140949594210955303917341943565357189676336248618192158206449244860607485674318710582302281872520563779270008406066396482771463412709891656056021046065891127375824309047963886604576526983839250715486629781433920759045865766195731498070404871255319243548521983482351966266791914000145413086865341899795451334260954769841893838649208454676222272239884034313224826951258720732543877160583190833491130162965463880498672302694443863826410919735117201168234365444316591297679575492145105035243235194427543530576291269381595836545705956436226117720471067015688308148633504259268036045702738647248893821878764263403976444602356431832755384001199979017480243671281774644361054113770294638401904910581943591315254200808529317872063307767744444064629809108221732468092651273860510202580336394997432113030127976206680688843168455734220396850226559530094569108375190377573681980503535133680749057173431876452099912928144928114481802579399623377136870782566839360989582969623940808223906332918689203392075746957606038691253839750961273829647903737275204136136753081456571143475485709044345156695717522112822569614439867048280143022780201864880990148031570662254130579932945391819233884787798510506038031934018864054264918533045993954627786790978719909415104182747285403075635291890759324286377501941473426571871526062396736377114874010027768177658938177575666771174634328816130062396186026903800169979916378434689634512561486751174744735352139590859872398331639237256303808588900963808472668805220955765075725589048166803120942756376778504468256201015373196695159819540748610912610451964836815697670986528986636507887648579912813839699450809170076095255060348590588048002225975628751633754723086454885703054474005137275982602421172565242215987997139956303114015971187114859436020542300908583810297480586374168227407733835920380258444972497635580326858830531495742841844609695447104278421089934181949289641116253649958092958634649547440348136649008257766108816631110998480999688345427868691567286878048711608567399357498032439285201848964759555456464299678350246281602416483917683537072266755583797998574461129539238866127775105536716689895577786964319933778965631351256676158495996889587010331421484593106876704141679289244976556345290060547461835481218858807968636080156961652349776566648636410144357873518209833767336982355344752029510928898302958563335860354155629691027527725470414376308180417380202017835066177872669847805282328920820559803093424546601235777339695870829594652829965730032217476475511741094520719817850911816039419226261819171520457953072038257751952987872484445865150701616578033431864176022101446685900063447896340776166332402328973507589708844926478648247551147984598214111176316040939146040841167920206191358712658990054924956583801929428062365984)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [69453588596499881215373420973871694046360770047577412219880731961114880575372420380383065832320778239]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 35643591282626785438659613584963868320583483690982721970717013695652534814164892112369884691104207509604679438431781487621275682976314297389405347145758706447531348468335895099972149674383492050425922986849973002524158995755433891386734008030133006728951852748900449274956689891568517187487955473064122158610963106738357813446937103631638534098591109904225175223825635989016718834888757173144280878507594683862079219038232059111441620655449789627327349312624150678677567871599892123274236928112936943962161012136680118065877791273679485987348481108564551995149816182735004344686723818744837622736692935310962548802246472223293085183370116968686650319825844187627483346718001275512101809178346042154682772703253504231979302010527962702656341748790609063859306227943487425610394930991323140290415182273119740179060754069480430997075947011334553599645368534879388757745433101180154856722101830126512860272679014269200354790196132551025879490004087616414934674400178297679754069387763208545949331072034549392947946092272361666347891979782468713888718137909401316350054318797427029059206782359578992293608179320650441944244685030341085838902598790224181173110093906584056021066105490763625051521952605262813174438707046399292156586892503553234812451586381743216813542715774610621807059837346161190764798207797791161212561604760330155827036688253468364175701335502846920751411276982667658589855291064183887396924902146204401057630596694487673883062749614433371289665430922659289614104118241974816018451210327413988345128417784965528679463137053035111131747509876888333951199267031799907907482843824467279291881719752131222409637856491456124164951226448387730048869998406393073487764018167329811567304823103706703977576179727217501796791609628659372889127704812490960569759611058484028024132594459070873858161136288078170455961451132945306835413170750693175494624602983495965522195197002316284729589768591161693064387627296655358593631271397077538302369869729802960377745601669294284507798789923448864923353584904790879263001897499538635435584703715208759962648049192160795967739019398168973332067856471279898851427109868064819539719825536197252535699417900514414728365885750142452098698694377826360625120340173802243785750049195935173489258240858906962127140225875946286931450046057463635089064475573742436006723886828970118734171151315739273078626468028596333639816429267136921422774492155095936623948202799674955842597561611583573859681441527978107738453795968215301190086352804119582517226497281419356599246976306707136551038469742364990142684987171331265833519983923689803955904223268487493631267659502005413651238559798176986616942976572020983852446080534359690861405331685497708594284000273254383379539133120887512432008641282457538503546716705847217)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [126335341695266617926560540534177005695452241843966103904425798986847621972146172020768770]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 3 s24 16384 (Replay.Compact.unpack 3 16384 1073883402341104)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33018838216177913022771334325848080443637464960943410916690017566862212333576 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16386
  rw [show get s25 16386 = 33018838216177913022771334325848080443637464960943410916690017566862212333576 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33018838216177913022771334325848080443637464960943410916690017566862212333576)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33018838216177913022771334325848080443637464960943410916690017566862212333576 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33018838216177913022771334325848080443637464960943410916690017566862212333576 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b124 b125 b127
