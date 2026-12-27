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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (leaf 4374789))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (.fork (leaf 653673445696395303623195672580) (leaf 18143619719177)) (.fork (leaf 44535120011273) (.fork (leaf 48933166587913) (leaf 4227337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 79716807745551)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801122309) (leaf 18143619751945)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84114854322197) (leaf 31337759285257)) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329))) (.fork (.fork (leaf 4276505) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 18144022454287) (leaf 34636696870927))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428711542787)) (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 4210983) (leaf 4358439)) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 96210421899279)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 762625470141591779518863147028) (leaf 4243765)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 35737953558553) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023577) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 70927023349823) (leaf 70922862583841)))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 46734412128261) (leaf 44535388905541))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 57729259987013) (leaf 57729259970569)))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4391243) (leaf 59929625468997)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 43435743043599)) (.fork (leaf 61028197556239) (leaf 61028197523471)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 69826438225999) (leaf 4211023)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 44535523156041)) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 50033618231379))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4227413)) (.fork (leaf 4342101) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 48934106603593)) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4342109)) (.fork (leaf 69825364451407) (leaf 69825364418639))) (.fork (.fork (leaf 4366867) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264549))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482311)) (.fork (leaf 62129454243913) (.fork (leaf 62129454227529) (leaf 891386950410734484999266664488)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324303))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 62129856946281))) (.fork (.fork (leaf 62129856913489) (leaf 70926084186217)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 64329148555347))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 4301323) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 90719709601923)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4538757) (leaf 78624276406403))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4538759) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 92919001391241) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 101716168220809)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 985462536780692576485103419406)) (.fork (leaf 114912857825423) (leaf 131405532487823))) (.fork (.fork (leaf 4489615) (leaf 79724190736521)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 119311307055253))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 4522389) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 123709622067353)) (.fork (leaf 4424089) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627)))) (.fork (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 122606352326811)) (.fork (leaf 1025081454921766890906921844766) (leaf 4407711))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137)))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 101717107876007)))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 128104447402121)) (.fork (leaf 128104984289417) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [88, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267)))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 100617327796375) (leaf 135801968418983)))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 136905775063223) (leaf 4407735)) (.fork (leaf 101717107974313) (leaf 136901614297269))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 138001260044443)))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1119166711812874212685653246020) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4506053) (leaf 4587973)))) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)) (.fork (leaf 4407751) (leaf 4587975))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 123710025113807)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)) (.fork (leaf 4587985) (leaf 133605092925651))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4587987)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976631383)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574))) (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 122610245066907))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 139103322218715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (.fork (leaf 4489695) (leaf 123709890961617)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 133606166782051) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 1198399711211152762293703704676) (leaf 4473317))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 136905372803241))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4588015)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716307) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344083) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224686305))) (.fork (.fork (leaf 141303956250849) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1335331) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 16 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122370514961) (leaf 137998441078801)) (.fork (leaf 138000991215671) (leaf 9664815120))) (.fork (.fork (leaf 1138723) (leaf 11677319179)) (.fork (leaf 12080021515) (leaf 1597451)))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14228217940) (leaf 14362435670))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 16 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 13087408144))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 131951059927056) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 14228283476) (leaf 16107331696))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 113261777895476)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 32 1 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 138550545711156) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 14228676692)) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 138552693194836)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138554572243056)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2728075) (leaf 2744331))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 1 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (leaf 4136971)))) (.fork (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 20335165456) (leaf 21543125008))) (.fork (.fork (leaf 22348431376) (leaf 24764350480)) (.fork (leaf 25569656848) (.fork (leaf 25703874576) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 2236563))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 3121299) (leaf 3137683)))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 2236451)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2727971)))) (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (leaf 3530915))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3940515)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 4136995) (leaf 4137123)) (.fork (leaf 4169891) (leaf 18322145326)))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (leaf 24764596270))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 33354530862)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 18322194484)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 22348726324) (leaf 24764645428)) (.fork (leaf 26912129076) (leaf 28522741812)))) (.fork (.fork (.fork (leaf 28925394996) (leaf 33354580020)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2482243) (leaf 2482371)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2744515))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 18322407502) (leaf 20335673422))) (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 22348939342) (leaf 24764858446)))) (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 28925608014))) (.fork (.fork (leaf 29462478926) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 21543682132)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 27449262164))) (.fork (.fork (leaf 28523003988) (leaf 28925657172)) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (.fork (leaf 33891713108) (leaf 18322473046)) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (.fork (leaf 28523020374) (leaf 33354858582)) (.fork (leaf 18322686064) (.fork (leaf 20335951984) (leaf 20738605168)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22349217904) (leaf 22483435632))) (.fork (.fork (leaf 22886088816) (leaf 23020306544)) (.fork (leaf 26912620656) (leaf 27449491568)))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (leaf 31476023408))) (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34160377968)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 20201832572)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 24765235324) (leaf 25704759420)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (leaf 4374789))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (.fork (leaf 653673445696395303623195672580) (leaf 18143619719177)) (.fork (leaf 44535120011273) (.fork (leaf 48933166587913) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 79716807745551)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801122309) (leaf 18143619751945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84114854322197) (leaf 31337759285257)) (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329))) (.fork (.fork (leaf 4276505) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 18144022454287) (leaf 34636696870927))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428711542787)) (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 4210983) (leaf 4358439)) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 96210421899279)))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 762625470141591779518863147028) (leaf 4243765)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 35737953558553) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023577) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 70927023349823) (leaf 70922862583841)))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 46734412128261) (leaf 44535388905541))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 57729259987013) (leaf 57729259970569)))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4391243) (leaf 59929625468997)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 43435743043599)) (.fork (leaf 61028197556239) (leaf 61028197523471)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 69826438225999) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 44535523156041)) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 50033618231379))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4227413)) (.fork (leaf 4342101) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 48934106603593)) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4342109)) (.fork (leaf 69825364451407) (leaf 69825364418639))) (.fork (.fork (leaf 4366867) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264549))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482311)) (.fork (leaf 62129454243913) (.fork (leaf 62129454227529) (leaf 891386950410734484999266664488)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324303))))) (.fork (.fork (.fork (.fork (leaf 69826438291535) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 62129856946281))) (.fork (.fork (leaf 62129856913489) (leaf 70926084186217)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 64329148555347))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 4301323) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4538757) (leaf 78624276406403))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91818818592899)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4538759) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 92919001391241) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 101716168220809)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 985462536780692576485103419406)) (.fork (leaf 114912857825423) (leaf 131405532487823))) (.fork (.fork (leaf 4489615) (leaf 79724190736521)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 119311307055253))))) (.fork (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 4522389) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 123709622067353)) (.fork (leaf 4424089) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627)))) (.fork (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 122606352326811)) (.fork (leaf 1025081454921766890906921844766) (leaf 4407711))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137)))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 101717107876007)))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 128104447402121)) (.fork (leaf 128104984289417) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) (.fork (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267)))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 100617327796375) (leaf 135801968418983)))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 136905775063223) (leaf 4407735)) (.fork (leaf 101717107974313) (leaf 136901614297269))))) (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 138001260044443)))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1119166711812874212685653246020) (leaf 1119161876109595754168954421316))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4506053) (leaf 4587973)))) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)) (.fork (leaf 4407751) (leaf 4587975))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))))) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 123710025113807)) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)) (.fork (leaf 4587985) (leaf 133605092925651))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4587987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976631383)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574))) (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 122610245066907))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 139103322218715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (.fork (leaf 4489695) (leaf 123709890961617)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 133606166782051) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 1198399711211152762293703704676) (leaf 4473317))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4588015)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716307) (leaf 138005287166179))) (.fork (.fork (leaf 135805995344083) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538359) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224686305))) (.fork (.fork (leaf 141303956250849) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1335331) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (.fork (leaf 84122370514961) (leaf 137998441078801)) (.fork (leaf 138000991215671) (leaf 9664815120))) (.fork (.fork (leaf 1138723) (leaf 11677319179)) (.fork (leaf 12080021515) (leaf 1597451)))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14228217940) (leaf 14362435670))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 13087408144))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 131951059927056) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 14228283476) (leaf 16107331696))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 113261777895476)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 138550545711156) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 14228676692)) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 138552693194836)))))) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138554572243056)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2728075) (leaf 2744331))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (leaf 4136971)))) (.fork (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 20335165456) (leaf 21543125008))) (.fork (.fork (leaf 22348431376) (leaf 24764350480)) (.fork (leaf 25569656848) (.fork (leaf 25703874576) (leaf 28522446864)))))) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 2236563))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 3121299) (leaf 3137683)))) (.fork (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 2236451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2727971)))) (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (leaf 3530915))))) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3940515)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 4136995) (leaf 4137123)) (.fork (leaf 4169891) (leaf 18322145326)))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (leaf 24764596270))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 33354530862))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891401774) (leaf 18322194484)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 22348726324) (leaf 24764645428)) (.fork (leaf 26912129076) (leaf 28522741812)))) (.fork (.fork (.fork (leaf 28925394996) (leaf 33354580020)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2482243) (leaf 2482371)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))))) (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2744515))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530947))) (.fork (.fork (leaf 3580099) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 18322407502) (leaf 20335673422))) (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 22348939342) (leaf 24764858446)))) (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 28925608014))) (.fork (.fork (leaf 29462478926) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 21543682132)))))) (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 27449262164))) (.fork (.fork (leaf 28523003988) (leaf 28925657172)) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (.fork (leaf 33891713108) (leaf 18322473046)) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (.fork (leaf 28523020374) (leaf 33354858582)) (.fork (leaf 18322686064) (.fork (leaf 20335951984) (leaf 20738605168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22349217904) (leaf 22483435632))) (.fork (.fork (leaf 22886088816) (leaf 23020306544)) (.fork (leaf 26912620656) (leaf 27449491568)))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (leaf 31476023408))) (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34160377968)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 20201832572)) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 24765235324) (leaf 25704759420)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,513829190448619188720340998,37192959747954937597960,62721974620447916003345,29856974738307892275596510602104851,244597423605448176702958263867608043553,29858083935002714665165517558812709,337644682622688423273183280481670402086,1644360053834124907879560590187592116539431,26611551472501694385986224773140522,200727545178449032575217684647669960751,4476666847251496850742612987952,204715715923834479875035254791665913907,26611551468874179003327384360587316,180786690887054981592196098807461842997,43567507215594198805125342282715195,42512821916204311943080085215842364,180786690887057399296261342489443831870,24502874215652749248897149037776959,2341300876828104719811335405163223560130624,180786690887057399296261375476134842434,32886730854116157514563312765433374896712696565830,4496476306026850073976747790407,329669314529127012267222960764056244296,40161567950068951842328705229721675,334986226631124635566015799560618381388,1644360053834124851059899494347431228936271,13470597561010530488816491844017154292746227792,22068687851214777970012097658523732,43567269502090665129625028923592790,17525824332698954829484502415052890,4753999269073820604872522731611,3169205089899514502266808701020,334986226631124635566015735788138664029,145237708894,110339657824,3644650234838908657026756776033,281815159004971260743622292214492958819,3644650234838908665822849798244,337644682622678749505226878858565652582,147387617383,149531234410,129667010667,146314006636,139865002093,310730685879104983124152430,133428187248,3347527697054309484932488564849,129667797107,146311647348,146312695925,334985983202574757716887362800646361206,281811264772426257750606996552715341944,142013272185,3644632100508856551023087980668,3288099320137791868688260272253,329669314647975301553575518833496035454,3288099321908733349556975439999,1484759985806680735895459857299617038740705919328587905,3268289863133344097525284802690,304675872088281061843701891,47375869029320258097284,220668398984603230484223859161219600563,25962752021863400093065534578921655,204715715834702797636837746145349112024,186099059659935641976475227023529480417,281815159004983351034998308820271501589,329669314608361220000863099292069925149,2177964678688214697677821434983189379027276,165503815042186733374693632004379283856,51026389040984576848635014842487657519480152173934360597926308,34401264525765547754731697400451495,209004190203027195483829063202642501465242642108880671530757198254,265862476172014914599720371987679809967,26936109646286007343011323707789744,43162096766047774152942870219264433,165507141466300456591488745399573549495,2308641084901010426155525582032168899842536,751328401830199965595201289394025873053751355124290026,220668398865760987745790957904384791020,43242750948432238402841872903016942,180786690857339584946068513693184037359,418008179023745653544018041589658890399581408380118029657154261488,28052081036439413030568988419567903394945449778136879435026631387667239415,28052054036997221760876198386498029324492139070688317935035519056974451199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7916546102345926441197550183626115741740271348154031296678310238707070210430441913328780384380904138192467983957681197580557469684216094196492816731222551621516262419017119941780197924326918347692861062856070544928872160020921476504823068129571052295725340707166256709338405395524223265713759748643376439277540264255071682500832954222742549926096348960816680565207529716848690849780406502723505641465392433797939690383144214149967071907451193701415167178109887913518285273767064642492832693382126744911966296299538435603560818922752162002624426519857474869447394479461290209662915065928884005364366205163848820679161211142172655561152523576280521652899611609740099552723641006551537888001510280438750140002321476819454302007059952652252080034689518879165704610187943215773206750271031896716981233104892535871840333753586280750154517345176731108437236701341644280731158570592857097943627802520692279438432890887941974712522737256595872155660893563652438893346606367095090795609550284983566436266384451553617156410714890530878917848697926819648916964703084352724761958190592233386934769090261031895530409274617106364353125709596003273974652513050692734257479761006326162502738337851569188814151820605896106599669573098085890571210951316593235214905736368965721083640664941674798707332563453842710246676007418032876011201073512258882656668352226108366754527256311794006920144746396542024077090109884825106098551517001144702941717753751757084940039736124148946837398043594679166498203886961451842910030580737066632109167316577585817468352455045804227548603300532502789778439831665324636123682553723654622256786688924029995196432069098200121685040578104826320412205462124221268571405660428266020551695370802189208635951852132972249227834219570146930128479815903939070637377716943501483747531908433223128878605069594186374739095305905278346550206991282101939106644439940742731511960069097600170945107878601443952403866993945318230754849825933428867010599486658722505963559103212674280192655032537212539623879950731276657869574968533717190933817992134239428144914817838105694675872427761798704419987044879255003628347802427226812675827094896018542559479267032310235643806206418755264248722474876194550286576476868483220596183174667234744032919751889017851011114452766419542468782670327750718243009994313325362333844695076239230621949477978123366334369534852735819800474943054721993853170461934141578002894805087601733968469820469027999980060153462225492177103076207572679474254144067686302609138402271892727571284258254732950594114386377872450488347511411800310532124360576035515119379763473378118680582872990574290673422176233926831242737836248909237491236723315791995543631975632936612672348558824148366250688421146449113390520080634523151670970386607687690231166545967702461195068283584805609747716815621037397172306799046467157459212337861960642075167520475161720000732617367341564932286592447476506743070090411534699936123820155237714633206057046241439428942140447434086166683535360741038878357052247630124835860543017282416532145965370364004115457569193752737279444501346588012550944197553088310007940559512795940167905968726155580958354601925085655437264343716593094399693982203145698284208741405689738578614495385716619635328974)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [40242836255903469238386607994999340,285803329997958015855437189731939979824,41216362200273177273388948142854707,265862475835286759219624245176182510148,265862476172013705378752852179152278085,4660951431708368403748095176721478782369877537641927937640012686433102508540029625811676511778610393684120143,4912455596463784758257670165073,568963797815893672728103180625915150410448995321749275209682199350456200344267398255543084059647070704211,180786691213871151963536491380830638676,289791500822561956476607493682885169749,34887794776707811614253449079099992,41657524977320113908159717963498964063937754141281,42594189297145527381072347183256163,281815565128544398711162796566763541093,244591987919657472650655796081387278950,4575714140242945341170752361063,4912455596463820795857493037672,29856974723800339286011030179058283,2269384412978320175602011585144014883999853014069797334900279001639280905807360811538249421423,44542568424457712653901311507501684,41945152189828673927506035142103669,312791456391284436175968292925433035491251412124885025521789175504925662009917503442257599356777809589832330448736891,291121134486348403863161126539186868860,34400779250852148744550678072136318,200727545010068633427437175704557556352,2236791837356968398221716454129464833423029519771142354890100754449610805011147424239315063426,2911758290802529200292499755652,2373977959347879584934389398718513078211207,26611551472501694331934218119287432,29856974723799453788243500499112585,200727545178486508832921899181491557003,1644360053834689409746400777396955475513996,24502874109260193320881697697501838,5031294213457524220588436394639,265862475865002157194043504385235358361,38944454997077333451023074685096602,180786690877146625427060612515202601628,42837340469862738669863241236419237,43486615319706200879726026239840934,2249014053214975314741977439313464528823555639441386313492143277350566091666847202669311038122,45110475893359959425771834543510189,45434994447018386152554990564086446,138791064239,138790015664,138790802097,138791850674,138791981747,138792112820,138793685685,41944676733798531495709248820712118,41944914447302065171209562179834551,139867361976,139865789114,139866313403,42269195287456958222492404841288380,145238495933,145239020222,145237971648,145238627009,145238758082,145238889155,145239282372,2204199261735616620841421323114914782846206025472487374879922507259940704214934036940380705477,2204199261735616620844071634168458209280423334780735715978148187464769703072053795133276295878,140937827019,140939399884,140940448461,42593713841115384949275560861864654,142014452431,42918232394773811676058716882440912,143086883537,143085048530,143084982996,143087014613,143087276758,143087538903,144158790360,147384472282,147385389787,147386438364,147384996573,147385914078,147384341215,148457951969,148458738402,148459655907,2253088125167644286911864019636739858711441266920469844895189878044445855409254117888782242532,149531955941,149531693798,149534315239,150605697770,150606615275,150605435628,150606222061,2285680700788996064292159150651289909288264761219124824905368125234115956205467505187716600558,2285680700788996064294809461704833335722482070527373166003593805438944955062587263380612190959,42269848960903835281478738002481904,42594367514562262008261894023058161,43243404621879115461828206064210674,43567923175537542188611362084786931,8762595218031459531729811590746868,167492788613715547790515867301322298101,45191149885203199064922868645237494,45191169694661974454170502289363703,44785739406633699313910045381366520,44217831937731452542039522345358073,43893333193531506056603218662593274,44217990394058842542234905365320443,44542588233916488025066368329192188,37191878787283050468093,40242836246231619887554211526120190,1646051404219967433205854907450140184630797961550331909309360354645697462197748318194369827583,26936753373896771997326899487871744,15553690544418354981137907793826672120071962627329812464479854693388504770491046074105532108772097,15553690544418354981137907793826668829062847984917728154541489578687494805019314806945805411554050,36672854840490146402280107889758979,4912451970867007620265117258500,37159692081219339868212979138925317,3169281252668908119266956415750,3169281252668872081673844429575,3763492480381300689683561190152,2614577723545570838075144278793,3644650234838872628229737812746,2674044787859293618926168249099,4753999269073784576075503768334,4912455596463784758257938600719,29856974740725743914825768683082512,3941850147122770305940413682449,3307908780684068547398021354258,3307908778618033211142551573267,3307908780684086572792720855828,4991683760158784831759117456149,4991683760158820860556136420118,3248480404358026903089242706711,3248480404358026903088705835800,5031297842006212819711761978137,4991675297235325671585865274138,4991683760158820886948710454043,4991683760158820886944415486748,4991683760158820886948711502621,3565412400770423373424913290014,4575694797429831507103957062431,3288099321908733349558586053408,3288099321908679299764377228065,4753999269073820613670764811042,4753999269073820613670763238179,4575714142308998702820921643812,4575714142308998702819847901989,4753999269073820613668615754534,4912455596463820795851050586919,4912437462133768681051288769320,4892646137688395506226247963433,3446574990340905884941785371434,4734189810298395324043813131051,4595523598870706597417238139692,3169281252668908119269104423725,3644650234838908665829293298478,3644650234838908665829292249903,3307908780684086572791647114032,3307908780684086572792722690865,2674006099871630507778622296882,3248480404358026903089244672819,3248461060364195340917863093044,3248480403177309174984658391861,3248480404357900795702069695286,4496476307207441694694159094583,4476647504438383016675817689912,3644649025913053013600563106617,26936159182022499016046890506031930,281816538773338265745710202053815702331,29856974740725743464459209144701756,25962722369331634563314672255537981,3307929330356966659838521578302,41216391921713714539212265485669183,34401264525766285732600836907078464,26936277996459205673996728802874177,26936278003712760627722096963097410,40891843652658051479112226904380227,40891873368057206489992163032306500,40891873368057206489992155247579973,244588337076039802588127547318951383878,40891873363220765035519318435795784,568963797815962939910656149502133640749580819887064313534690157181562494310746881716340424941612758733641,181245115454917082018488752111769658049384592708426,265862475865004575045682733644121641804,26611551472501989533895802172478285,26936753373896771997313703469290319,29856964820279139505146324918506322,38944771949623418457329287430148947,212690516020814649356533831414234649428,2308633109533045621389528261846635585475413,2341300877963929563555027906908830953804630,285803330275256584802972368094839116632,2874789851868243486443135362184751184417625,9927211731229301491813348974700362963012832915998164568839835913670614255320114220591542862631379679980032862,265863855375867962913309200399693517663,372203474579307724337596985681841820513,244591987919657472651178308204752180066,38182514128554954197144276516160892442831090174273533708658793784310930266475782230949673308879392404607901897571,1484762178059136712309388905867018780776934723655471973,29856974723799453788243505062515558,38944762012251852933385782236812135,38944762046103104066194100110496617,38944762012252295673273344550507371,2874788520043643710325391624171279861748588,40242836246231324721562065900442479,25962752094399687247816819930993520,25962752094399687247816819124769649,2341268975356205881830385713793776831861618,4575694797429831498292829459315,212686865177201814554580206593533055860,25962752094399687139712835882324853,30830530399283615249887734573470585,307072032922867508349105476205824906107,10544838505996790911257796658915108377841251429427411424125,25962752021863695313050305719440254,372204367015233805325378681560091399040,38944762046106646003185838929744769,26611551471292768566371595600466819,10544838505996790878585371873455051089480949450164382471044,281815159004980933183323050757386933125,26936109645077081523396694264648582,26611383109028836191610010159289225,8141604095638547892120304075643675190909192072249525736335,2285680700788996064292159150651289909288264761219437057119542106887621407599518975532666721169,26854563988681688700292493863916434,22068687921332918247471179847046035,3288099320875715681430851163028,41216391921715633288841700593537942,281816538684205374434173162794622653336,2253088125167644286911864019636739858711441266920782077109363859697951306803305588233732363162,2308629786381926529147720057935600102413213,281815159004974888111430989679873495966,101248867491562818833801255342198914292288746921722165474497439,372204042546194121397460360335843201953,372203474559489802933572223882201469859,4991680133381362016668612301733,265862476172013705378482625205320029094,253903155390880393044860577660962050983,1644360053834124851057981014944960557257640,40891873368057206490011954241606569,353595011675925481313622101479824364459,2989205819554688886890185199009368741319596,285803329839493228493781202322612229037,41216391921713714629284258033079214,220660853759836975911567445240203056047,134470283546630348015702813886870229444198434116531,34401432955729326045929113350575029,40891873363221060201438896029602745,3248480404210543035688134415290,180786690857339584945564070951157765051,22068687851214777970012093631697852,5716005690453829319751669583890992020991286702870328944601574228399038,200727545010072261828227523482348884928,3248480403915305045320213468098,348928272010818129802198241841128772548,25962128096456232452716146101064645,40891873363220765053538114991788998,41964343434077515671559410883274785456876090745899158254309677809013167048,40242836246231324307301269463536585,181245383063859461951829717348181540571412602196941,3049094187148236516265884678856758157972430,30830520495764334128664042811560911,40891843652659379770786331343197136,40242806545342526317200218160272338,40242836260739172444787531461333971,40242806545342526317202417183527892,26611393006504373730557868005102549,27098557110553226165562958680626134,11330096293040006539402480719477573655202960343,11330145297688932790088040097540943955692164057,38944762012252443247225932884710362,3248480404358008888690196354012,291120890849837898483242083660603266013,5358087406120805716087221326814,273045878583614306423549371841975687673709658175188277737181326672185210260580503297201120,2814859607507293618933214021940750292456417,446096283949101959950210020,271182714529760371142984030935738749926,2204272368433508911225842639361900897918614130113257571826099412431900731774427782463882531815,138253991962742876746046859520825103337,2236791837356968398221716454129464833423029519771454587104274736103116256405198894584265184235,2204199261735616620841421323114914782846206025472799607094096488913446155608985507285330826221,2285680700788996064294809461704833335722491049627968271201460430954946489541348929803818111983,40891873363220765035455546491966448,26449272401930184010181749831209969,236968727547448260767086522290024252662352056466834517009813836790,289791500574969112473386972039515608057,289791500574969112473386983034631885818,446104400660633770826765307,134472424053356800607020791140520260550672199455743]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 132500334310204251424572181168998281562113712474658184092827885124046492199558309508081261275299454402178194859969015927040462914394270506664859066874903459708768175810474675942858079344929553622131234382718987647167411589354723077811338715600002766749644017485627898257864008288941273539740068737459135318674304709844859343781872600832158860099963432543280470707477408801035962198528198684744958546355380315306771895705785347332245159820126361964784367053307288124429698347511673548518328186304634035114168762787958613158205641837279519991274777546891717476126049341566507068688152717725245986027058022407879572792501584790218016783489155142001540740626535128747652254739500416478000933639902859287280041163930765316254640020129826293938192086467386250163958989722463594502447079074471243636361066626402475289042876313183074168208513483100946078087101994362008915394674221572421607429659005407902782719372900698617250730263365866737991758785118011637876452580162205538052687278922685579699195401554566222430854911571282687055193303930113716336946930050151254851258987607842619851636782742483546428175225001321319014968206916843510432306180832618768088738129778933544760673078325226360752692258986431664368167879908604245715056141947021862337862346458792246286731223163284894549252986845226772153849968135863461726861008002142740274908654558078515071327626937160558804121199106672192623264068621438829386936451639484092404025540767340971370757103102369531068584951765723918536564034225037404233870133259465871630013376718788892366812369810971844629801257861245635331681693875072280846390080944327613987002953751341179787811949497727088011350021365577859164952156321252516090940573646563020104084848080758930856131159719976505405228155733285235454016065260147366536072778545880798976426942137818760909106082538610069134970061403365509285691214317302770216448544620027386600519907206212583044863296072142779224047868344389007321882113312169370781244356024269019768052729764672956501713620676735648963273246094869519060434011107036332248021856226465238298976075964492045505417353707487083450863974863498386896502759128213696604006576544712545283306092044337146650935880024967984200750983083966546372996075202913100614959410796703991415329500853636034881629149075322164737911356019270128925107052826122690487923269666851784808241210781135434345995630540559021239533199001924327225545947030321773078794591234072170761352643454897953705748022281394287390472856361511264355279021798582562704348734686053617417561149001661565606668058583012234178221355316188083315742407775579619009422516792316890335195888534096129948983553240828816842147745800600570987561746878166063242589129937562340529660153791664612535919348049612847143072857614208295379026645964235850162039850800804234117587394813102567590809807323710316658132094081184961658993213689306383269867560377724394108912734049525626882587974954958246709672914308493321390560343700860304038027287618776635496746890546682443447883465952092208352153521063787704039794566749177896540702623477831418359435682822482387189753942108750249418327966539522978127831535559698142994578225172695226022290976279392297975726645027026033477382150049692266633591152855262535772119880038198392329057790008476762350381889670521690962401098215727811218706309457495090664559081854075683368334303564365917519818240726250229668643961787563201083434436528954576715221343230566098908769475346850653297241005756816031969561182502633878375332789007949002707742643077399904708282388781700051676309169838623852265662158298153956682165362580798466055038353487669108453047163406077138589342261510055066840379052007361382359829898925711929534847092391833392438264183497929457182339507960820894964253594133055096883203430960896562112480245199641299426630287508944325492560328427007143025919892740612694383593419375102286949771359416529966792401289210518981570455687521947466010512730293591144895870560861253769076970058250777964699795778314394080501729737495886584303080246595174327011776692855526692370168796302632064627549873827066498062892204522252720770942629557438920657646262717646499113009117625381887761064792488972271661186485461768339494305551649708121916939641838561115434200511342204024980527808307517989927300644096934081792547037313632154)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3683344577108404082041001899416345426939822300905885093260358901258885099299279877,337644682622696886934710375181049500683,2308629782487614741473922008970908514128909,285803329829580036330057194135986017297,40891873363220765341772897511543826,25962752096817538851017280993006613,200727545634048443732645679314963469335,3644650234838908665820970751002,22124680549787531966599505094049096421189522461,25962752096817538850997489246409759,157129178440825475785569305188822543174088672089121,180786690857339584946068513695331816482,522114764616355404516894425600434800604686262963104021299695385487022237681846918737999219624772645906217543987893289,27098557110553816461373319265326123,568963797815893669744163739932400286821946386383196130996552232646288312114672475384955005537931687629872,30830530399283615249872344632398897,329669314529122173022133540928552866866,26936109645077081469344695127151669,3644650234838872628229469377594,353584951561122601090581810463697343548,25962752089563983933305310782460989,26611551472501694331934220267066434,1898643865285443723283436009988607034797710935658902362614927927085875829952892488879776732227,3288119872614595078127415235656,350936555684355638941192705867319153739,25962742176372263093350481607529548,29856964820279139559226904380085325,27098557110553226165562959485932622,4991680133381109777697224823889,25962742190879372856668437665584213,354245183993957794326849152608494523479,180789044280397931634582743388680098905,25962742176372263093370273354126428,29856826167367962083766625080087654,279013757420531746129413958819737537754915131984756450346466894394903124224730903803597928,2341309521597240974910751932697014208762987,348267877318712142683245419468543038573,3307908780684068547398826660975,40891873368057206742191543141799025,30830520495764333570149508827223156,2308629782568744379888528690664498496017526,244588337076025294150126596262206149752,281816538684202956582497904731738084474,34401432877147376757435356195067004,354245183993957793293813470082250151038,180781498580257865239828013289903985792,34401432955729326045929121403638917,3194238792169980446235328471632780350489139872074230816696139332709091589234103437,162184233775764140360870569237741704339,25962752021862366931282220647486613,312388782488263136675976098898378429591,40891873363220765539929073771058328,337644682622688420911333418336500749465,271180037271499730046202059476307809434,2308629782568754283408842757536114598483099,29857420400348812579478538015904924,22124680549787531966617639276617321827729314973,40891873363218994166107038874834078,40891873363218994328232227413595306,4991683760158820860555331114156,38944762031595994230822947792098477,2308639755673024554432259088073268546245806,904040344814216246511890287541567807235314452946588847,281815158975264327168581900466495165617,29856974723800044570442618959860915,4912455596463658604682418623670,289792230989302851790598324310127547575,1287211729547928504647561370817046115738516938911126714,27748455833809861944499745350948028,281811021314183953288591506789509633214,34401264523347253393620483181909184,40242836246231324739686416377222337,40242836246231324739686415571915970,4991680133381109799686920508612,13732644744760477662861209559583293774399115210816079598789,2896650335486922270927977336381814061733062,271180036964461581656322212317681587399,1644360053833817841928238240636792016901320,281815889647099267244372945263656178889,568963797815962943392343778012201936124422825143630263026270148432890042128353624484860824847899000313034,271180036964489387983389212711083316427,25487200825636342672711644599295976865938598888774705562127732465980671124218031088866395910699896522343868669504545137492866363814581458,40891873368057206652088755677861075,30994037522090575153807239197201621,271182714549567412066698020513477563607,34888101777375073651259213396514008,265862394705648344612942549387177366748,312791155741122184783172774984360847512123310883485355977815189341710800565088844763398993941397927504172429297849567,265862475835275876673440246468148991201,33103002145452433817909320525550819,281811183563557262187635827371307963620,271180036974392908297564157524103140581,3169280052597579674625787073771,4912451970867007552095396336877,2341300879343272075559443289259857728181486,10544838510016188251533900306310942291436749129148376814836,4753995645838190659735691203829,2003795266946496588838275863450103894021371,2308641080357651632479820136886931633214716,25962762000337853134059480454010109,4753999269073820598275452966143,3248491284690277327364642051331,5568291553857018631293487414113087820339846512249218892335785096934077200728453752431747285809885617656941494087225447689,42269383506330724808859309045880074,44785739436860976929011275919660300,29856974740725743986883362989511950,271182714648602611815201425556213863695,22068687892318255800852101250422032,54455112777958980424982,3683344577108404055704492312309478073261412180321544633830667403748942290739270935,27422946905149826026989546490664217,1898643865285443723283436009988607436532222000406471248105451012376526460503640934577985557786,21905774902143333542426947486848283,21905457970150020451226353882207516,36835133924361464071286379633546525,36835133924360283479665662222243102,3288105366537777359709937374497,3169277632975053047279622984994,3644649025912980896623501022499,3644649027684030448490648081702,3644632100508784434046025897255,3169280050826692261144004302120,32453915507237153225034192329905450,5199430377267353556949168985387,5437327665273008792122359420204,5516497788721093635854842369325,5516500206867916803487610148142,5358072899601013922925197595951,5397684562711358952885683885360,5318272621038750063339484910898,5278658539781617894542712935731,4991680133381109799695511459124,34400779244806634040597222914266421,29856974740725743968868964479964470,24502874146737336648951355551454519,29856974740725743986867969558222136,34401432943640363051731204000978233,281816538684205374286563181407927276858,265862475855098636879760462186579236155,265863855375866753692341680591165986108,180786690887050145741343654714395563325,35374988619123491063346348387079486,2003795266946496588842850655980383863051583,180786690877146625427060645501893743936,16414829489969284127477428128339126327112668481,2285680700788996078769593719799984975415625029062369000722952371582227900211423453080246818114,1484759985806680734566151157740958848232116842340291907,204621648525601571337586618223614160771671452456260,1211817838284826842262371701013227900758400809659792265404656201763083682276264273724510532512623084442949,1287211731689061386545984753071077159515751818330379590,993848156205877428237179536917616913653569662451258695,1287211731688832716795413882423629771671471279035389256,10293790752361256837777119048910054920884698256117961331885419570562710785482751925132973206812068173845108041,1676260544721728074391595157167801099542558120644515146,41964343434077515671559410883274785456875522759202093493273469692433208651,3238702954437109865277979729876116507104795546185836793287291044968130231015839053,3149774629902851027192677213389444193873484197962624840104987620450052947452368206,26773830569670458164952863059580241,8762981469831269181649889574098258,43893452080509369971880380652950867,862311481966456641026256861575338835238032302225819112693119128916,4753999269073820613670762747222,26611363294734209913816903898600793,42269383506331905562609613042521434,180784175838518508550489500568850273628,29858014665971545108014037271483741,38944762041267400859782167568880991,117320226144,25962752096817538832985289760183650,2373971973440353332822661843203198518170980,3644649025912530536666133599591,26936159162678652884555691091957100,25962128096456084878763556424652141,26611551472500956498200064340235632,271180036964489387983281088936362644849,29207858387111308239065901912298866,281815159450642974103518793608595772787,1256644727343960665399368475319431081322722420922473812939416914962191522002441593653116117264409744905588,43242770778445114142980012639425909,18056800352138171357932923479065228271169194038892438821857754342607343307159315010820370829940086,271180036964461581656322210144965105016,180786690887057399443330880924664698233,2703749302401941072917420938620,666201497062666986223640130661319111583151661148684496252038542599400164031462228717724347307092429046286765660050815,1644360053834293267727412465343777556862339,40891873368057206489985558176896388,40242806545342526425350395924059525,65887010150625506511631089732596156705984235308453672570164616,271179956122054274810954279288916678026,37159692092101738279995128829875595,4595523598870706588606110537100,36672844918835354475021980060259725,36672854840489556052283616873846158,40242766921589124758391021220959631,38944732330706458010655569989899664,2221528798401352623796457001004328005932433,2285680700788996064294809461704833335722491049627968271201460430954946489541348929803818112403,281815159004974887521045105129060308376,1481004571746467187767210688394810408146329,281811021304280432974074240026029594010,180791964947377231140621025841147811227,3288119873500074831258585699741,153395109024460806454235273201045672264494480221545476262073999268106466728937282804244019079445484958,329668097554835392978500526735466337695,12176773166748799644962375064497673980281460130,29856974723800044570458016686970276,38944762046103104012139896580642213,40242806535669791468611287131788710,271180036964486970131641859677476361639,32454083870705731396463146419361194,40891873363221060705883835736954283,22149460978615287249293143823652268,25962722369331634455210688206869933,43243523518530599723453031593022894,99063600559,291121134486348403715443065359309673904,2814900152450046574232880324222248418612657,29856964820279730287415817493976498,4991683760158784831759117424052,25962742118342052648240021454493110,3169280052597579674625787303352,348928596598719402675954264545849152954,6670228798411354295501745248249089763760267745608138331579,301056916859746096622605757,26611551472500808888218682208196031,568964344695422247050419995650325543703272812517950476931860197242593003033248011988097527675087557498304,38944762012252443229207136328717764,3049090863753708684814371241263970011649477,247185070290305401031793019236869254285631605973893228261415430344008006869594195050632647,40080557174451183692190109838808520,16458891953818143569227199245614054489710499279,40891873363220765215667701577127376,40242836246231324793692236832839121,1676351158447707021379429871965142916111817388424500690,446097317110909466358945236,40288013329350044784085,2308629782568823608051042648757317378774486,281815158995071367797147947480680502745,10294171509787712933671080317948696873540283310973276842373665279253703898007182035021446563058204771465041370,44715231907040337171931,2236791837356968398222489598016467895109635726408860013918535825082125720479530886142652323293,211377797268800762796605497370298153798398763116484192605702024007700523084691792012252639,190364379786527528689797573576860951731489330009568,904032306555553959090758058844574930838964656335492581,18824324433768419273541641257096678,42269215117471162128203851665413607,134831242885678234715287371766528706132179909973485,850780496270947030184693009000118460968403774504092543313112045040,37970849813664483375029323817424370,4753999269073784573876480513523,38944762041267400769710189517477364,1229735796222249275946831239257775454983375619142226782889898269539975245368214759107550282231599009633782,289791500822561956476607513468725761527,285803573664171828623017455461854549496,70352098171046061644242832330181737909827791619024131351110058863330221045020308461576631438087441853088254924283,225985959915699186073219292574439839228,107677697782156332955455546982673157297491663838976164132886014,47371563053654512604671]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 40420943155073226009180622177745865870427211129767791885348657271722327567099311110528324664275608935441648601266003208830739987923610531445355260995152525552535833570789397326333183419322932296430119667384238125221428549803148511210921570931939261021376640964630895898581319013161248293178001671557617595107723133378047615229627315489843790348406426097267088328554183031233225562661494358765777801752822095955593038887476227664478636084675215138232042287691232364329035374058055646978926727841422595796456171982111584641876733008092204192169009463065499845626347150013371672634406190060647894009262130542901939285287565384300667956170274588115811203837503172181600274277641466800752909385132856724784294552767496110696804037201041881160677072369165458128321247561816167796082667627227182793419631080316424577746723777612559305661010884587536509101304554915899810386403665574531957687478223832742451213199794167105703635803013637145013010892663951006617740785383816898590322448216574081560465378994746534016220881747897826828714050812572381375403650151192990649788188622662540801991793170542864498324802818092834152684746754817014324195265667851651177763692773992998151402996287387622358286237577535341918042186968691582889839267758858270208182995346039443352417558160879708665354872006778698299271242213926507055413838172500528444346982130780760577430121267770539674574694036968926464673050251370700823707861416058167815707341439587102511578295560121827647030291382342538212149010475853001680548675882932525940577396598693810903808508672319695815495536429656260553177732337287660349858149456079964992780971294879051597004125948197364615631506959325395053055433164586257283630649505719063251285703412953181014120768848029770594459007043196016255719540896994650544774569448425314240591249416914912343261416869373349061017254050240720931329489098875107712009551598356703704964098037472750657466967601676228372669816027552212058607309297849784561919141797883746378289032801960856571974552512358617558722914166416124080862071362989064288621464765597453137250075441511641726556158438393209851548113310426615040771721369490467814753204536072828736715795408475754972666560280033623488760101621834554263350222975327851473524408573034389796075341405516500593866650859163839074648455587526519638345547743191310622731315325329834661176603073360202774279346706729405743343007425982663754334122697215326506455049012213003923640744837309302758842234747326744934983698253207627063409659407360658880200329646709307789899165607176309412268012328828086559773530669976741925041943579568736931736631719581888307320847765761224481785488399091146185759901392205967666984974616862631046140436372569209811620144559603783200086241720914572373399438766211713777216115671662878789075707689797380746537572319220859273891922047379248782713233429271306782799605581426504071051675906323052617409973879761154201524266013131316808149119531349262962645352689975475620636538051674630313791762176740749289802813713038652485347193466524810974355641941685801666870359329748314210205920972914375487111560442528715794223117198627210251135471358438086943592035903236010467163944041780794553790019884680787290262230522748404680879092968583587858901579299817251556593159527931039291241603710234662985057927993638185363426649724280126889106231254989139306185446339644919032518628352257707353972735010412665789509587963651569132343241621503487267452143941029292391156178482518776780167008955883119010820394705525232153714450967939734244344711623661342122947520820267235480448817159143637985675261401162616651109170399285585718988794007827127495580862669934151193685927473769556008850398497285080878531487266926813547427582077493007521925739318773604145709039574725206138815550468068812182068858003395213628996458781786678433662220506945727703926555164276512035274845339851514871718617865698717315278750516327073926854021760815700030081603938376928011769620489276520609471403166129720846876297766800959183029411263700084131905127261050066935689358670896711428143133630407247819706803065058414799046373115442081436126190575901664717396930749026006)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [147926982212503276643355920533841282986159201968922580844106326305343948088806210103375654084106524161,253903155390880393044392170315171993092,285800165773683075890510620397005116939,114098476556,33103031854804450847416890883315216,14185323849531521833611848512425480279856340554062826344452064197486755936691032204393272899802644,348932653486757012514218377358037030422,2285680700788996064292159150651289909410885357307288572197750116168052661090632258717652096535,281815158995067740428888890052562916890,3773490297352181487535102891550,200727545178449033017939542416699201058,37930991895589221307940,47375869029320257705509,44541984052677983956524303715145259,25111423198109535113332885581654124277511383157483258131879472,330047521977629370054972977,2416733410593332912086616512053,34400759436557670040780546606634550,3169277632975053034082530235959,2009142084206316353665429595411869469873720,3248457433439234608620227499578,29856974723800044570442618154554939,16458891953818143886143477998843836195359790652,34888131550802225155689387042215485,4991675296792387605841491695166,1481069051069654847481852208435033685628479,1256566253950348735080214727650153188584557892592524576646169381161313547294982274389586395259785588512321,679723090070436844640318287855601540554005723168071507328406340889700892043081488326918866125971701020456139449701955,105258708695825956097131514980273238888610954925605628286408260,3564773477729392271590755623660581655619603823004280621622403601534413604081899077,3031203530523839243078940524740547776231735733665008902528583054425949902701073990,2060145019929749903983484868167,181448059778641439907432735099429426760,150108559209498912113762422430182409968393687376498882358013321205588392609267674515431521961796441673,11419359161535729140109969975728502133705283147,220665883629064880959728941110247462477,980554908393378670689491457617,221991379800125964548475226141070136914,140912772126152476445967750501308438100,167499928180405556846685500115184260694,271179956122053063819099328404272191065,82523053139773112329752042990311056619723255311494653852182906180301400861732534736915985230809505245293177476701,23550278466502216939998930227277728624161396318,40242806535669791468540917581387360,40323936174083364916466161992636001,247185070290305401804909994012092385456198510221180014169006965715746883093285310999828072,341258444614200913996833975057638725687079334980982378,26936109643867417779956117622101612,2285680700910427713158130064066962817573617410748355692384563645650703087064808026108253705838,271180767438244250514482370692709619311,3288235933625348744044010313330,282480259840127418054408643319870985846,18824324424095979590810715439765111,1069699889406013868998261839482,1486409877147907927196495103754901710280316,38944762046103104174287089580906109,20447045878908191852312442534663807,9927175895313426646942498246593378518076400598409207156207554190983409834792724717276746098204009766811604609,285803573664154903513878810671579600514,4753995642296361760984998614660,150108559209498912113762422430182409968393687376498882358013321203594226057366949844074616947957012101,18457297921373341998381990048904619425989373598157769699686319831182333100643401441960377950934663,247185070290305401031469494938341003967533119441087569392978448499481038490787361821300360,282478231539745929082918361568576804491,18956123469228625498762482120811265660186367629,14585821418766692474041013206472306218271971651386336554157306917004559847665990445043759168362126,1306833841974327220991909158584722452649616,289791501119667565757524818067067639442,253152949127222840737185785753584311656177431000662191279016339964626656174819978004141716,4040897443360881755720910542486,303475802705556403893311128,3288099321908715335158465959578,41216362206317806371462094016386715,21905626349338176376777806958401180,4991680133381271876496947713694,40242836260739172444785331632641696,4660951431708368432268588259774141407190802690575478869509253363193033135619043731802171453246309417874626211,25962742118342347886217193354466981,1676351158447707014733127633763733895507530537201899176,447606166437992490392351740450328299844841674001001433064397706923,36663600013810268202193022739620569511224959097976106096450075137488819911,126335341702677311637627457281283517976502727823840221444416653739199570352306661756081885,289791906777763158809924318839562704607,12359313232959697640099936883613318500259034929358932547296,285803086440666001731105780169392461538,220665883638968400831200044745595852516,41216391921714895130745019278202599,3248480403915251002112605722344,3248459852176353591022632310506,38944732330706457938608985564255982,38944762046103104012137697557386993,2177945404801116462586411520497713007826675,356905019179506169472387071941473015541,2308641084819890700932639740295612485342966,30830530399282434243902862874023672,4753999269073784576075235333881,271180037271499730046202059479532705530,25513157709174282682218376104739414928141933905928956340705024,22068687851214777970012095779477250,3248480404210452950499029423876,281815158975264327168581900465689859845,1017796326450663813898155357799849828476367701811500808,26936753373896624423361110571652874,26936753373896624423361109497648908,26936753373896624423361113792878350,180786690857339584946068513693184005903,271180767448148981820602349378037618448,1383003664255448561511985237838963123902946215083480851,2341300876746955265890076960502016124557077,134470283023916752339606839867814281903061489424153,33103358709663842742498945082857246,167492788663292395139384021668213462816,40242766921589124632175881371555617,20446095137324601907096166590584611,27098557082746899278730761104463652,3307929331389984325761059297062,26936109630568790988305223232165671,22068687848796336359231651895088936,29856964820279729855037263354238761,829430722539922471021843637348746570093618416639514467323327518509,11240931419214543050377778482216664993595922222,11240838829844005601466082011698819913825392431,414717168879236304982082894318116039760058303189945678332121323327,265863855068857623359001335084450584395,265863855385767855564563582384811284300,281811183622982011441178835392545429325,40891873363218994328236625460172670,40891873363218994328232226607896447,2003753402431452441791945965064353345869711,1484751216127785373920747068845963134423286490103027610,29856964820279729837040461594138525,15421802053945493542592582817740873958486344685225793741213025164955730628326074390464,37159692092102181001852897859114945,244591987919674398055266631612733233091,13070103765463135331502226614322835946057890073998031689669,50624654529919829279749522989525135897740730116498588047775709,414713754135892254627747362206146678494023130426191325711517882337,32453915510861569230414072198469603,13732668690003615902810059699139143446690659744077180901350,26611551471292030678585439728965607,121319354978374359577964099074269142554329829447657,26937228768260037665020416604116970,18323798731628285118232301192228575915401457825967755977558220632323280273196060701339314187147243,921583801359314651065495956518384289653549538930597951556893972461,227993175492478769536458962170263659535904663165759402491531344303546712725493,220672294068872745154884671992878209014,281816538654496022417107622021683222519,414717169909103241459708092318226617814378687274782046231956035577,568963797815914047565657821179006710889193964213830720383318697681510523602925457413335401644740360542203,1484724909767384794220878966251664282476891680591255551]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 14029155139916436600453558458715612140334189020699600067923053642969799249577702107068800518734456843162098277481874186090857267712368140545249181548242166524190979973933567956230154916228806160158115693643525421555626820878501718873514135360714313875438336086823936149342070689191386394481857049741955029066172687128251729417577849876147713591406379453454036870773254996033868060537959950064528445399768077474416859685005911435569598961960028569230826612117658929324942161035952368008435799786899420869989575552584747111586548838906948935507595616142560345830529959625480461663621902883837201077825114511551184627309377809290692996523967754184035994829594398668701184755467113102090940215008985586149445630993340218874016513550939426547553140851560169928628618879003999333126563991785829023717078243700833782152197782892151495406426395938718592489465810928289135669018231336303815179571160611757969715882893542603770827773233467535934258610979923119690059975402760423271138498354240663677735134753483344171247074989910951313331157138088079262978126808195844338960455379201239664306143121711932763683334348863392723936588709104699453255930684469391612986036694312284828406083340759549381175458352124717937578812235726802269271580039568888716206118204362478924120682336061630953164733995501518044010143830934582657369984242630285112972052057633728423641810096891379915980731619350788884945341360810184087522135394871765118309284441509350092174770858100765723843883825519394457123932787324864534876900760577159192109071546083007258062788992917225370695053838114062257771290708569881190398843645558325491575382377102177511612094758664825467002920996048758628628499037995237907913834770697850480654745710372601607467407443688021919114850831002446979385143272714280163775021902369513962424751196229872902271426880030183324197869953755376464824196375294604043639430199873402978287011306850129004107046657500628374620778291145315347725532926378844980652428653509560425056124862288245195486147190427120118019588565553216362658482090356970026636114380482757341439762785526748960492166517066678906370709863379843902546608944996384203846695462574618113117693470975932083575305514815601097349348084302310245008027987997130982659091031545804562839993079581977786809430406156518242308481625534934287367603598527934730247541179767291622933567585567185841420202528513538590408492862265486839537282309642251758133376975042221123436125897565665673117818714857906467922042987022223696745323739836388328033270635627584454887831980971934428821443805211018891172110806320006471453327740852877471386826150008951997744647230372189120137496563425475562126082867177289334118450718628108563173660410794599491938879920892773640398883694576437729599665986295018629902787066598864790333618424268392050733883638543889412940837520569981481686058187730976633356813648357019670715030815090311226767704274775441267638244076174853418263476563152454013041130881380136505580006255060665106208787485744842140610999523815262937868346389021717101763575396336876462009900261920666593547483529085784912506337071558261649646446213530710060486849166456944759887585748513381349970044287334498596257703087828801150304791648887558190786338476275804835966158745176573155431874290548701705233117998899642620789610655277177117276159850157481882921710546095647502481455891423184684112720598843421097298586850584825735889857694027729488326367257929260157062195731146382825916577699984177062568672340609388876955455881523315998993432879925245854025669964474503402)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [181245115454922399173920214842192416816532108351655,180786690857339584946068480707029899439,1383005125890874026729080467310815207747940216016902343,281816538773337057115110561200664221896,46825518616197769787405677231235006635960620501555098592421988085984074074,8478225339786434884097833760559178528532084746960409407251397719779414587139888115568355104102863,29856964820278696837386727805327825,1484759985806680731905747628988131621336072186959763922,610794830793294707874279549220054087493399963955384586396780720593452613230517908403458309053600507486497240580889045,24345952098994858811572815301968687656229955837272006974212478204795277254288039221719,271182714648602610782129703237834250713,24345952098994858811572815301968687656230268069486180955865983656189328724632989342171,252563705030939839641123597313348868573,90988825629423440748023746096770632027795907942880,895967350459722260662761321967559040817162809466252667252076743675928276306057133688205918612357011479012,366887454814187672286943430155610659302,281815158995071367797147947480680503783,231768049961602017554512267557311796846156628427024823213426304163183605217250082609699306,576324388217209336990204723267970171713807454263290442292161871029377131177180310931262408938415559490071811205634539,2967429077461865220762482914508515754777069,81927092118125105834258418425313503735136573788312422377348978539245971114079278612008481290610470909388409543151,180786690887019920381739585985157634544,3268310416200443119517873314290,364892882584409703295672612374565231091,43242859934308968200162970861476341,135891429498409334605341157953917871093598086075693001521245812263923698114471731014478686311146592758,82525878736787793704432359702802638553203054298515790587109906630583111128338581500478386826782478883956877695480,10073614885226209972666459982393513400290785380845431046107055038243270915927041801361800463153956001243994617,40891873363220765341770686139243002,289791501119667565757524826864502839803,353595011656118440685056017081438378492,690826548481611155528701818713287953286530466132371518756559042004513584975569248177665811538417223411387165273758207]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 615384628984179181574852782628208896500294006957193596662915601280559380916301617836386652007965771203025696963684844668102197031319057480773240766218118831527243890959365034885019000358050994411530646735896818948704030546671828707371219363791586875529510697907086597101235447710778642534614513795769106052316799037797119942945479898609573302549016783767146804516485124264386703507723421250361964614260103752769878268282601387024202759153313648102369863505791648123016295256559894987520180551006585159023280166982085672866164564260907432993470527014304172448537497577370691199305899672130186541896405812722853624671547745420096741634195575688255125336580414489975893648538942397893132812208393980115943447115223414028673532820970589919990971727210118962455525646873555213912586748248757633065511836258991924786566515179146591837419041677296727174402701067834269990925007783385830163299878103958492441327556195169104419605273981970454534817002978262492572170121861381560682670271165944251772858108114622355152852915281370105516860905112508607552562579587555187895833328233247154741811107545772323155508932022915417519326169064898266641783702163860655276775653740800982809610257389088426652107135193697275612449477122558111469090998493064041108207725897007197815341385959294184202945353406428110054503979919855694867145106473630491043079080145295126342573141894234346467520357187402877376348001817710879697298203583170951517693016279651457653475011954645244935321715921537019422886180024409406384290784901364253834807986379044462945317688626903349191783065258702886198500806349225700679757541601025142340241586026370573477543509008408769106480376550228831965227189595062775456099108642019012836931441392982694116670295041298282168538610253658061966883207995650330814696257192862757458434589797492253523653452451891967926858511504681552203098641242502563915982427559204088705473817894905422995647143423672421587145919476226792921522714743228422743578114884333094952576023980087825208694024977925190391978534767263325913761151261378346926592129905550819369557479092991721080605835784815873266452239378051438079713209021772043477321385472306719527992351232421088728512099024627127742604755811984717226458267339508168942603474109947287335110515781768089055732685561243070030679271994751828175791013772289935123278100458193969255570323503075140126452392443717037449784669547370552261852645141457847888099946597267398066546076245022051873498504891253340786202242360498174817084756522362001505855350344908961957702580178911493914701083608881399097696407233586800276839845383648921242462192098075243360373521988793256062912203798686298002201215877169761521886297130954706036739519418329880487370109501566857354311103749301032449001914010021487812149021932999411944638269233427236309906149496132998701142981685249579683700270001589389699927983168132280379498634927652292022946404113659565487710169)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [181244044981035926398163225265158865411997170145795,2221528797427796945896215346076442461739527,34401432941222511394496344577284617,993848156205877428237341806108847068824440280237316623,69453588600573953168324035694007858919292094511698387785299976827347697321792618140842255073581046289,231295732292589166669357977060736408082,69453588600580916422179082309421931283000337280302564883420721258116852667292806437297076876429335059,194748527886597060954438363504550474099199276325397,38944762031595994302880543442180630,74556796699004270321168920005789641484371510898768049558183579201844741252227790207419847601900839658013975484989,18724988894587500787876852551469157275535599377865822506997768798901707341809295072364172951165513,335788009321350976820467767162101807843476630402950525614429542046955998645522294513602623762339910614869607374545030782685289044,8478221264718500142583299944629954275290469527548870728419505386495903813755045813633418860272267,38944732330706458010653372845955726,1400961865891750084465633453931906459156453945992714897,29856964834787577542187751602297490,4991683760158784794366862727827,360820050377098394852175183886048778739347224885803028589471499623289882737593982086689212303924621919187543143081446821888891542,74125583746306014296586458856075011195848450563143961476700840,281811183622982011441178769421579328172,1128900803646213898560856861912523095858139277637787249111831300445949240007008809283533135017587157080749,18198763916503880535684250723698779866188749486,181446518226377461109133404569010805425,61846091115797093430004476394898834823089169921600185867659904880554744498,69453588600582905108025833253527704799172940194804828166753925718463658239392422644339571631052659379,34400779243598298606864944455752373,26611551472500956390102677898500791,2971917980834333351022072180416099567410861501516200933740380771413898380325427898,2971917980834333351022072180416099567410921394535849008372240007604324022231505596,60127351070441838501715812237602948695592041665738490133461703268581114623540722938603749013274283432324368538301,7339764534966044738978980986035516198192387898649717813175511701643530068667664882632577580759526819250674367,4991221952192211511089498871461996562305112103110200146672065516264859029699716007686604331534627242730691264,4991221952192211511089498871461996562305112103110200146672060400117098563598277388941347531893902248398396097,4991221952192211511089498871461996562305112103110200146672060400117098563598277388941347531983994034839460546,4912451969686253841373817510595,4991221952192211511089498871461996562305112103110200146672060400117098563598277388941347531893917644245539524,3763492480380742175149576854213,74375002863887123928807659021943756376283051119896771709204620123324897876592536435413096831343762118,5278669425574825219746456312519,826535263452210327648864243922902347212310368005955358727103815384412986028366725921501219585240848243400,334955235183481624156939671593096608468201294632376398655795353994237106932365837769835139930510389937030833264237257,492563259969059541006055933850443537869149568516024240487562905679809964596642165433447577295459811090755598304778954,492563259969059541006055933850443537869149568516024240487964738270589327582414590890742605565878113438505116264143564,334955235183481624156939671593096608468201294632376398655795353994237106932365837769835139924464432601326786265062093,334955235183481624156939671593096608468201294632376398655795353994237106932365837769835139930510389937035232384490190,492563259969059541006055831995163276335117185408357614968186066355840463037738925388443047406321140600292961589238479,4991221952192211511089498871461996562305112103110200146672060400027873799414380749507744759368598253329291984,60127351070441838501715811740279727110812318594372485038429980921406310582942951034826634328694347150232970697426,492563259969059541006055933862379720516629629225004291158543981551980158112505191184721472032072737150285404063242963,40888090232358596698845174755016675838403478348678759601537518797759271432997088370207518981274847227677040024276,40888090232358596698845174755016675838403478348678759601537518798124646842329814099758440189453917982590754724565,7339764534966044738978980925327113316138354432416533396580046446047868484423171884348068341717549591151352534,40888090232358596698845174755016675838403478348678759601537518797759271432997088370207518982012879133407220701911,60127351070441838501715799804097079630751057380232863306704377090002047398250650703530113941118769499364783135448,4753995645838190659735422769881,60127351070441838501715812239060024475317947058836386483688264721399233162078188371763853784503134602237690616538,895967350459722258176145139896913598412148497984549499335920495471736738210271780279071962649416721079003,4991221952192211511089498871461996562305112103110200146672060400027873799414380749507744759368598253060856540,29856964820279729855037263085738717,60127351070441838501715812237602970931292671870588080407360888537640504350392552931822924538779005159200522345182,334955235183481624156939671593096608468201294632376398655795353994237106932365837769835139930510389937030832995801823,4991221952192211511089498871461996562305112103110200146672060400027873799414380749507744021336696922268867296,40242836246231177039593454716754657,45191318283739038639238790670097122,5659071313057130615134903126915170921677699818140532505113645187033080677887401428363795745914768226058696351315413539555,993848158881901505218739533760214541955515054213405413,33103031852387927499872723498965734,4035078225666535771120881301146473900989067630735472328751894055022958490850856875359226568917727089216411142719956687591,181245115454917081531463333616272491819670737001192,2967430407258006159068145383198879702981353,204621648563708544540424405741253886809805369187052,1508705228632775590832511816707015457364425294203853549,4475537111060823755150515471145089051663203014889661388726815812590319,74559915868322107894809515285651133727221675287522532519064699795677030184372183978801231931110661955390237055728,12357666999157757492667079903410765023141169667426895118057145825961233585863338631386384069657917790234551163388859720448009912725904113,3772272901642662893789794828796150386492663635525108512381111592076593932396665587,2313979915028008040275751801677381080554228,7339764534966044738978979468266158597151977947602946546452955375105344691910521312620197402464894866100951797,3712319154985114579254540749425922665957420278486641176092728620724526038677105455543570638062359518475756798028017670902,22124517204281469781004442167215627727972866807,204632709733331668595484455248590324832108215868152,19262901070472419506073660324660250120676213824610402986616065779799494811219444764426191228424408556216521798504846146568868664447179513,492563259969059541006055933850443537869149568516024240487562881159881310742420431699895142890512873190929643367144187,2009098880077712182611919666799948358327040,366256081061563015701848285751425414933375882320082762347249112125843954396727852546823266774489396692656927904234291315889937155,4991683760158784831758849022724,70652711621641112297490103160561222411373389995472963977576200039624008923860860539346494139415150336686945475336,40888090232358596698845174755016675843831453508902205925048835073925367228760492482678240226234989326548552751881,55467842586218553377583070299884880104351715612301609358888381149396689695005487294560059109858174130512090733323,281816538674301853677060103835632278284,2896598495838376544081034305819939920321296,25962752094399687247799226938989331,1287211731689061386546633809990270787535718814485584660,6770976878200507004099495886216416028363246534704786298692429339525952205840002846286753365742748290617809686,2308641084900911383697794528023898035067672,69453588600582905108025860392519475678253540635452351765575193643094749736009071761976024260853996313,281816538684196910920219998687172238106,48253450042457822045272578880707969263812730855786638967730990486715061813829107251021690754005430536931182222107,40888090232358596698845174755016675838403478348678759601537518797759271432997088451337157395881528914669683710750,7486884408921021847371742584356228225982703278931070023492893078894857470239791886166970954666159890504620831,70273907754918977420541717077660675669318573382528545569349955168897477374251440068424159386549721888,30830530399283614961624373072927521,1128900803646213898560856861941471339023351423791721193276190870274081214608906059745767296220340601068322,8807603649199690506409906662756142640050867495071344987830070590261781792167252544150447172333455516769557283,271182714559508409081389116220311345956,84326733843343416015070165714541094959080398905737085313140751446259180440467455491692773046990276410944610900773,29856964820279730287382827313306407,1238726763732810444338454956225120827308328845729534873055338797869767930293039495941958206312096331995944,84332219898752646106404945374425258114588042374852057851929670088092241759759870246483197494234913433766479797034,13070103765463135331502226938910752933639117512372444568363,44707944967666228039883194315926289220130954218743886482779622268757824361222215842267691568438568379255238723216181408406317,43384541905146687387684535739440290136155628824536583443012865465422776320334268201193367221517656663039303572025961798015790,1377623212093755644253787288521707671558959,26936109630568790988305232090536752,70273907754918977420541717077660675669318573382528545569349955168897477374251440068424159386549721905,199442039594965884157966269130732882315615967409036574430580474362979851502996791739292473,1559551234007481323756235237268949200290469786037623610,9101171472046419716936581187418910832331063304542005976692750088024948927589594619883311787040348719286426427,180784175838539060289296848475253906237,186099059659946522308851758686101838732,10714344916160042964549467182988182036019435249676104894878773871761501842866118762234662346660753,30660122517921226174889738574367027416971849273207133888111015459390629251632506084249,43893620448823244052956347889720218,74556796699004270321144473087335902814845880506642809071738601694731101245297494382695797355046112427562523270049,10714344916160043009015443339620285505649225112767885546888388437950980177832059185749802497448867,46359112196564013999185126415689080190383716910207242281890981373982973864519617525900697429858727791238408549356800435133356,87771913553183071965589235163039187239071213884117697882312465087585859996688713965157115040609967022,82524282461751064614668431189513348721954294126675463814978702612955778977989537867904479581367702683646037171129,5890273409660319543640940723202928082312088232736837807333032280423467350786998354741092107657770156108651490,1256612733128382926474066922250535272622026526453073106610300441925941059629597166228615745866789708635107,9101321535764431433797279419817699443000746832530377965227677671702520225848386076252690697425649712251378669,2756250988688314331328698171248265363163257100516154041558846720090484535397407318613295611156768697092278776538253608302339499858943]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6083130138556712608984424192715209944933523609279762348161754487360029345657133145459402742185033810392195630724023740933932347246810905619361025000609637328310581820210778719914431744570637768200327210424977785594941900208296707476000360728149289535716085446566340377182469699977051150180614403375569860737987549452146323107833793615061976812957434656322057188611059113339417936578725252664369471761334088675572765505965966479601010393947437989680805129051613888969298482739453121935624021447923969547548196444364726155719559722960257592999621794254814368412301687864904388355377146471791967375411976250335472201287568826256581791353583239312744562884828955909922150420707748543692171449789086873391252784079975431434341574151289555357299817971034001216492675930578951990881131022662912704472658926955496424117154545396466656736569733464281472396966147803986658148890013550500453547330919218175570613824137168688180089388557347805825509967573071406183887071569715681326204756751893767353810764572141809588847348671465473537175868507350117904369252914954584213667318220981581270545747040482611030299531614663285236268423634101400792531117343707673659625563110736406252354306032284009784313742919756334513999889733805056731758304725225591677501544217646318113586136641608126353898684365669161546691245146723536226076544697695383589154793468806900702502685333362607465390161671089326596628077209689237237972042381736345271095885936166607370184209746110724171397822562148011705889464873911401009383535422908321030359133240676380526023203030903306128063698960636028047349609533638703493149473533382352855924501705065501608168996211845807248036386683956142448451897868953576701697937852491365897829060284407676214476505420884511030561764450710936070757274697725662807691556677871636126239161817243472190127491225278660387111705847247264362784168243093189982122370639269014761758965257100897322452049657646002430301389967151712420155009376883791906403627779991222481833857469643114085115666008919215344796725973000653831106787059054735605134978263642155207262536113255533245619008522161597926030826579790113298792432485697347705694727512383530294555760153247056120512960700821465345907899659970622705490755474531466158240228902952143474852826544319399020980173779944556820086529326576997333033155878403736235829351487026188794415260342002053115775359011082529913216388058190248392584779996607159116405419908319371282106863374745609792617852938890450930519123750745770123403995940151305496518607393742921999100338417405674507218952061669977463840003023332851163560450164121531968758275255308506045190819909243077864395960834630760077887354505323637617374737355006172228210796245925199199433275618678600164036962562969073748952043041409430153445643686323862084035010242010304063876931021708089328616806567704593195415195449481395354040939303695795306924041963341062727111618844711212943171171606050661321734008239472577091517392826883308423476880333672711708404170313494242504789147237559127671624973847237125685241270289102560289839811785137220041197648328818609388091956629396295798487108724227875547779771874196209812518404483937216497454354104210095267631170623330893715400225971852603007534482585619574185504476243063085363981696781135108237788596009671690994795304596162907473767884247542649706720211739828525061009433731306183562757715257798076659183888498698279538044839356033810361981077225)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37159860451947081091712515110771876,1307903432148442744695979880735862064943778717001477648291325195280598167355410817982058831147,138078680223192347258214494765021326404458580778089729254717745017692728856436593530035053107661249840,120213550205164667029360158478012236435099306073399,281815159004974888111431009471082798393,89959231039784168258585030780952264371569993423702245175490520141535748516723806926290982617327344961,397747367876048603838520647,26692542433822621910448136922897744,27098388730156734698179630943640914,24978190467495476760430668757238696766329658707,1287211732179710479923571814734013226645302157484760404,6037057321083684120384033199719748207308345738170936339096400910922147777186534384675692513090885905578827095,1034939616673148789562723847724509097721201751337940596010647494139157286868129674286732516696,18725514449869395085287109810456766895101150656711388318550432923137640772184634013234368267689305,84328109949232791898264295381841860563522019402416366848774554812306234943092570258877963512974872669841797520735,14185323849531521833611851714849281619860776172201189599328020327174639772411036524875190465469795,24345952098994858906001741837247666298292964771610909721241933894318259295177218989415,30660181803470915680781795442711354858336023401128459177226341064621265558504729746794,131516928048843311485082155840737719836991534439549135328743853396364605462838536490462999954142272876,29858965443816120753322761093815661,43567457720965612307584063237168495,736945473765098166189213590501124243107816228950568611816547602048116841913980577444757229885117618560395,105258708704805422156892582509716678500819797798371677830454668,6037057321083684120384033199719748207308345738170936339096400910877535395094626441608188815824426773522783638,27188489101646804629579586310861360772799606853016450001133596177632457823243021756320828864088835379513517391590175050669482,1075146929833946595020740559417569817668417878242704644139345039564751018029890150141455776017228715105708,1480962036369759653480730837909009407909326,736945473765098159226566745387247765853748174789211731582078698709343741411469086260349566088780284272086,6037057321083684120384035021045945226090038912808773097729401269930977494004800475284652378432361605978234354,1824589971578437859563604765893286577568203264574181569737277393936249950660525390160038998062362092480187057062442953624091407523327]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 21464623771725351421002953555052454290138812518285971048542690784566962164317525328788612400296426215203933851753198866813974935064343574111978978766394345030357645481228661309838817292394103647585060890420249210575459820106002509788981175215720665115708433832677446312669871499109883023720903196833063485465843329899079579847251711718571025179697840917107685554592061964335878412344384817582049421674958752371763934433096624548167195315739228541417800936677439231759922588159973861679180363233708233371950884956971138621808743357827296525740857163794161630042141654358803692794697191283458333891387777871505040656107752351426397691545994487058473700933907213382483656488652977740942580536743696019509798314186811773158198587735625667041838730870714761411376306276141640824091953448982169924338204344174297911539731055288262711055618279123119014217031410740446995616594173945104437786120334054349911899746170690580060456069249883439973281212974919653569787278639750370140689670960217078608949145497421254508063428350451729176438332232221780474659135928635640491710866764534238658258044281688040246506730131712946461826463044506788887633729089636528038808247370969029165686085164832627714071207752978732038380750525644267030607358646533116275908435168893515230906068080291414432614440174075710750223255808426144162263900617264878094332940137606489480558062828603386366422230935320417139404452868992605441784656183553090741567138430703578044752598805114105387543742562702345668216035514231536819929216993530950338017867737069092507219587667631400207342037402038976268244245561096993903954078175586480858756584992791718687781821701276662421102545154384932384354597661554062538800457712307447733575520789745200183434339705623365330538647362504372309681691941181504926628487999783243123077349711404975899753965298509553840221872894784624423158543413735115974441173512520508142510922636815669446611551001658265790373299206359164868719218201685633726137942047015025217586061700448475595318365527977603390046159002667964596973206481331663769434606345774437455467598586027310696417210190225864182909937366666101167660754791839167894202091763204113576814203790796260391119835311309796125075186274590122656764414679742389859179535029156659836362974934558097025778546972659076104402067295350656859079287314878067217846679267904885892087546243269761905339086870510702980320290124418272228129675381543339873603187474142707370969781613212445964681873214671293487836974686430815106863976578791937949601363969968153512095086199314576613610455547012064228129465464451538825279616556060161709212614908456722325301781973478689900703614491239493505961072859844901088018457876306643616174254409290293713020529167588185295750604613309878211903367334827699418828501724412356518846276540537739467642504221303007425043240286012687582666533371627553140290256870868541919891314704924)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [568963797815901824352603284655379131786665287657609069700660037128950564671498392543464621517565971242587,127165540020774503640255624943365953064871322394250,10981343295650156724848844896259376050344773314970686491045916200716437662370250150548853783371571,736945473765098159226566745387247765853748174789211731582078698709343741411469086260349566108572298878830,736945473765098166189213590524645615567504498436565195650515844368751615793913691787029809948800176988133,1003084899099827415161693413912997400787905048651823015367160436918014287547779121230293264699574021883558831383339322765636710498026378682802175]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2998402495372483267759321051581625810595616075879753279227072187498682796483260715513177576943410692015322528568268044089563168758237834801344050955399524387939264119710540315342249700771593560655078171403206458348674639282479495726852369097027465571124874884036782665713286789339160063344945110574212778553440542849605681641531636799486808298634998780484835120179800946679415470425744524505228932563660363685447866515819296737982690194759951887546062857489904700156401607483966449870506890050248066235977915966847319733366991356638027854024223684745972599685268014905711411729555247610407771731476795930485473688342758704731410550392697369471855248084457386562485665143625629799289813648617971237495330059581645807980959253015168666510720913984887516901872407684325723410903585050549865514805657469351707578252649463296905442844323680942863958219689719631462702234948469975568790942729630536889173525341610013310069610656837700528176890945927564195904751939006741011706733633934475767372280978099645430292117921272322618173683411637293098708265853818202162277298034353829578750972546997127484695148805678851666724420086059858225156886638079105378181694196876622535247733877729060218565385933242334681695583767415310343086396146546851880901562258206657744800882490440869401119658985438737423343378668418156315838864677173683852477700218888935082143320573468627280739543759008640186966802157134932189810276581427022287180965603594337512057737876584671870613426490603481897882324661471640416192916132065059259653856172545878368111215109920873073416534954387553949962022645485150201334919390914261399524288603195512489835053696028134444080085200630841810284537548394877147002367988001831758028851886196394685614701579829717082110491888688474746934634995223564501634941996418116229023475200821782380951054571551779206505198015280030205640962055284261108238252362636757823872368550809672863294893522772050031735013846518280055910433058593439820877510070030904780814397060753484095132684516696656461437421497993207640375469085937505511680540759906907824114658636791727638851811854167200298590335324748693550954928716417270754559153548574311104590655134260674227610534202680997550355403229006737563733213321543887070506000176870378380884060680945131165029945111699876102778256108973179387137890557084449903498030284607699528460884573679308765806323914298924666708093951895754354208342528499276592429911826516258585040099289246341879866176745722174952813540807409927861807971429050871508773427132208802972936739324395939638371218745904894853269722673814590398107823169095773458698459059363652212358586552922788161795005447368596120364118311651607230520428640782790210519338691305589867563823278370698001016824037209230466180224673182850260719123358025211845326807449232851464124248)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1340496007769794522076275011750412115520602211300132628301503442470268268151624205280993190075,402582038136814802204467392,55468172856739037721349063272648445235066424187121992266770055649221136323370330284474912665761175535103372271811,281811183622982011441178789212788629700,4660951431707867745096526107896865847596362036491133621653305192503307771284743848914750484204040584186405063,60127351070441838501715811740279727110812318526969325754500694763664187385066667308561205278408655004954412556488,1069676919372557115727129190601,44045416305798143902853416001714938810955471691475115323159593759013555759586950780384272800370334610385885789545943944765650,69453655358327910713266018533093987912272676208349204872089594686544126145222512597104040546323144917,69453588600573953168086866356258064471984020693753071351195211974121373950023159891157596354277122262,72151889094243864628509959857693300694822396696466744942760718410084257566029881061465688875525255369227354874071,7358112523893965331443222995303034215871678492216192387309990978753445769731557776281066264239762229680677081,4287430837427688397836965618829481096511118935029517676166041838046724699318974653691732506301459740409799374692145012955,60127351070441838501715812237602970931292671937991240293793861577888563989569687076286709747139220669205837881636,1034939119228332536936437981522211215245379731018345536905435505359206076883224547012787675543,32534797560062344927824392198824345,5560009608957749298932915034493403543316653652997299272160804517912121945214655909789760661013337944749089181,2562385147831052732756653634395612655788787253882556989331961329498708540687111014124678286669831413353510787574537494942,69453588600573953168042394051476183088699815791033965349614250099727139154274379105808074664459739553,20991059131031533011424084226607369322575372123169491516356803430563123035626976243077964440986387966699983485172660740137379,492563259969059541006055933862379720516629629225004291159548415909356642451605852426644436278436865620703469335847333,38944762041267400769707977877266854,40242836246231177039593453910532519,38944762046106646003205631482798504,80118145535012706937511058643785761543686879470397098563066097427930874589616375639997429592502373091084003811753,568963797815901824352603284655379131786665287657609084674475597685944033023236559057492242894001058980266,220660610143140764863012393888818536875,4660951431707867745096526107896865847596362038137442113875281133584482441537698989300461434066483190316507564,8578357880239132882154445476818629921416730727319452169587667839707878554311054694697506185519533,69453588600582906079375138748314753609392032093072761703475192971262774757915205901329680485908062638,4660951431707867745096526107896865847596362036491133621653305192503307771285149695183276350868849122563170735,4660951431707867745096526107896865847596362036491133621653305192503307771284987435906447137505457544552882608,69453588600573953168324041121762041918488754991588310067545657449378228523694057490416505444509000113,69453588600573953168324008554132610568182912917125153596217445414853310542656484075397078775729594802,625545331550389955686970664329497124266649021540976843489663516511972318596957745485894991211653767503585492898783667,69453588600573953168086866355374586999955439539827360760933948486258078667503674943348872686227005876,4660951431707867745096526107896865847596362038137442113875281133584482441537699068532251463803542807842496949,8478221264718500142615867574061307872543613823540058668183172598963533205069353770910545883537846,69453588600582905229457498399558285082127447857783240047422200885951734210247276640559055708629344695,69453588600581910461553046246989347912953907473662073135519279569690400009956724792556249565030883768,69453588600581910461553017298967038583905051580915820963542316252194233599815714928160247586748473785,69453588600577931875661767953852104854968732906941269486312900787950876298141579516580149298026619322,69453588600577931875661739005829795525919877014195017314335937470454709888000569652184147319744209339,8478221264719471491888795615156239814374591554027714322501878736457353209764143550316400009650620,69453588600578927007816637398745242821541380820472231393667104426488370733146958190627508917601673661,4660951431707867745096526107896865847596362036491133621653305192503307771285149724918016548214238226535260606,4660951431707867745096526107896865847596362036491133499020734291209307608613587572012364816607003217049526719,4660951431707867745096526107896865847596362036491133621653302269366206858222642355948531929972941840065864128,4660951431707867745096526107896865847596362036491133621653305192369481520028478763318197362538981151930950081,620620080775840645785035250080101234764580426007509289653830814117644210357585456051504825085423894513131432032969154,4660951431707867745096526107896865847596362038137442113875281133584482440208146445245279643901188983725597123,568963797815901824352603284655379131786665287657658181406850898101029572341218818712804055054312349475268,9321347339181466582048733255680128157677908337029747366653069010444229209494455868528151470477199741886243269,4660951431707867745096526107896865847596362036491133621653305192726315223270050080330107666804421211461886406,4660951431707867745096526107896865847596362038137442162986982208208469288931616692712580587429157740501639623,9853439018091163115704439169502420876793829858754593316646382314043349616270294052588792103357957902042243528,9486479239532751673846707826254086966266379460487668336848368099741441956096136483297589134860337792193503689,568963797815901824352603284655379131786665287657658181401734661115799287654849181066448977227805689487818,3349261682015374023827749371623180631429827108396023721056393006472831664984402369064014948632403418079582185395092300235,568963797815901824352603284655379131786665287657609084674475686932484958769429593041178191939052383609292,4660951431707867745096526107896865847596362036491133621653304827350922226757038010750527988269909538448187853,4660951431707867745096526107896865847596362036491133499017742962866926834322425111946081752666390407749411278,689573290951031941168946830540012291720235870128350551922944710221889815850376013134066448110813767092031566733484495,9247955383469784257010539413009712727586948915637630259613267649564140084159286953717406409065190845598245328,2107400926288220703598024366046727982181182714734114339668723165167957656734430708341505926038641581095216157903097482366929558675921,1191613656427192413969727335655558764546138581443830819300032547768768618725248936220026841160850119696850,38182514128550852567830741875891125023509397802935366226873917924505963711659572284881823755387373508949023236563,620619780107341602273885283556492105200038493805859769340907252444772810628385568051424641100597174955857312825319892,75759250501384473100697874334213202846428388964829557987112190942514860099455294604234115510967109603356049514965,76360514105272211387537064121382383568916516924197618107247411364611478919664218586866386693553009437352306778582,8478221264718500142586919551751978823687721077287886691219855102797123064059489374908567601127895,625545331550389955686970664329497124259238327829788606982554973471416292494348466467293995113128482127079052601827800,4660951431707867745096526107896865847596362036491133621653304096377079773107961042419651813656584380613763545,568963797815901824352603284655379131786665287858574476791416154002012016626881869934026967977504714891738,568963797815901824352603284655379131786665287858574476791416154002012016626971004035445168464692259168731,4660951431707867745096526107896865847596362036491133621653305192458706280887926189623375700960160821540921820,8478221264719471491888795615156239814374591554027714322501878736457353209764143550316400009650653,9780047062379480827332892900852754094688339779101208320686779471182968084235462538730552542820225993318441438,4660951431707867745096526107896865847596362038137442113941138589793518443111387162606281598308653753111257567,6752628889272586432006609319053999332836873993399077237395076244433537623013358052735946824456992654088053216,568963797815901824352603284655379131786665287657609111612873420135440056063122684902941952384524924068321,568963797815901824352603284655379131786665287657609111612873420135440056063033550801523751897337379791330,620620080775840645785502497244208873351612477422712321281938103519301220518611660713475470814892809238952647921344995,4660951431707867745096526107896865847596362038137442113875281133584482435555199422890757973190105099535491556,9780047062379480827332892900852754094688339779101208320686779471182968084235462538730551509784543467074068965,69453588600573953168042393146408585423176914997266737257430837418876959919121677227829095651831030246,69453588600573953168042393146408585423176914997272727221891438124487217642170730254859946337364976103,4660951431707867745096526107896865847596362036491133842332663077057477123630450672962719803637414746369663464,824295518710032523438306801642333902934188719897348295580453419992094285554139111742731821410449256194537,568963797815901824352603284655379131786665287657609069703583308077897608036313276699627859268115298886122,1110982845708791469352306451377766558619486230921258371338053320401670962562038028968689650386473553338859,8478221264718985824665739182888509948897885674301053720792115701577040256661708824245098707526124,75759287204082110081181060800793585527267062861563893510044495469135154799194809685459581381498793986481568457197,568963797815901824352603284655379131786665287657609069700660037128945911724446321414303375729691491148270,568963797815901824352603284655379131786665287657658181406850898101029572341159384291996327162059811824111,74556796699004270321144473087335902814845880506642809071738601694731101245297494382695797355046112427562523271664,69453588600573953168042393146408585423176914997272727221891438124487217642170730254950022727958897137,4660951431707867745096526107896865847596362036491133621653305192458706280887682602631679047658743861174444530,641552095899176165527485952372339103388978014395068488928157056274422354759150627875016734275068247848164590788649459,78915691732632504324831644578229620985670530005356038789631871147792740884850619970618716164248209040978124841460,76360514105272211387537064121382331694060538606542068347446127472428760654711088379893697016555373892270228087285,2562385147830997682058604031568282388009688979879088252453095437665935858853496606236103947003192119017746735346779005430,27436385089943147854186543887391566435266804031997549688754132287216185208024757856528636310993592222037659415236644119355895,8807603649199690506409906662748731946339679258564236444789514564159172513148651548051921886956949076472603128,1508504272358124693929086902271821902238912312918322157965960183833158396711833326027291387207389643319714227075592314685917575094777,72151925796941502243122447248986800873129400137261561104799030400833439058239969469976823679019878160987209179642,9247955383469784293677186986941533051038159419291059854206793854352536329236412401487607452259598436353024507,9321347339181466582048733255680132681027250052790929141092583099908494542331667357222136631554275826154447356,20991059131031533011424084226607369322575372123171302865922485590319899381712030392241756737384943327375751460037116060344829,568963797815901824352603284655379131786665287657609069704314326516397136709589601976865777506123335705086,568963797815901824352603284655379131786665287657609069700660037128947241358090298403209688000303365988863]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13785732764045170243028945203939925268012889815991058354495655788556305813322633996066912135165467235828070864876752753155870740769493958425645891404535889864878411682408064925859992945782840812252865227683233991537939758231243557209412183214904315147851859869278017157294221017087235851733977673103852319071748453720253906938435528257052658429590601660473583966810773793681895907325705791166446679290110970350587267987265577684608212276880674377282635771053870638386950376834494352235559634200388911901735791410057397993215759540074673350521612181342790931824240389672096729964636197798931015595727981263550925271289814554607960168714762721618798908730839976110615501642561721970357601960325229176471002221886730109662831415752829347265794008359678600890224920309212525046252773956552761599400909334228799178172716041928523550370901058392669356299853670650243688779258999974872921748873707454458372777021052330756534532899053587057670068626089513535789522394054627248540043708272612140616051397963488443644741640730000116160936325318383301736721895565764238347134978392929852315452409907697383591338340477023644345804641838560388987144339976122190591527872652814929877091162208182871127283387995532949748383955356050492383833329583966241679061516641659851615012305573298752481258571328751098968462865167592362313674889129651575806072433955799706122077155307811414606284788023814656412843354681274151416309484839098282196659803265597419807223181899913329082555328311645809443574908517821273529357851650123446191846775354516663562718010526127231460603743928327261868454274893688998765629812642045410039945694308261997008323762164865861430799740379826525925439563879552169494132537148137587417551175301222589635944123958756060795316800778444876404932278591615030998105946166813478360201004831738914140398684571815375278138845497949931291753148421205251619991027133622353865834428767086561528357305752803929778171070529829999608336567977904266217260121972732944031607863053494373790879852433986575368929964687550946869141470738374390495733384653014429396398017232975471757795067255981840778668563482277785237145660263890708014648766954075200358290140819632933673912262979494013060618597688977793115851937940354355640057238200468524356443919475490297721941091508740940745832491604214725331017398274921142323113586522329020276091201686264911010301136547733815944529199073601375838888060047893068251817906545268722372151089207385620736084609052544230163702233339852128005894277979342562295670212796867080990454406023964678164328678177540849580239610716186960136579081597666017124696367428172869549086963406361960967268066701546820286821591964042835060528470565352593391957132477507813970422480749913290147593077734842502667043924559354735115721969332747761466071225079368282361664822041263534565366535481788768196128466437477599237333239487717318713490145282171349304600748117668339412020078829594592156736225578193941722272228663463405596583080237232359329345662966932814209867137799913824966931181852756644692652078310497535466191711750226493397003495189466555680585830531915897353699810855049715442437135849172169758929637826657503886532572373223741876599246670099421336725841907534941572701992619022969364268520251568775703323487538132437856)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5084326562548886140332845207530759367783460629902393539089253799139543433207815781296179464631451186688008419059452453376,76360514105272211387569656697003735346295928604719832298508803415492747353396852418470474562329589540446984577537,38182514128550852567830741875891125023509397802935366628583873143831833233439629269221167641708535059138327192066,4660951431707867745096526107896865847596362036491133621653304827127898438559257884985238958434702630569746947,9761699073451560255240006333690337399161967259187862120808580932244063402671229976828042960837254655753953796,9633263150956116250589800363553420530477359619794438328767573785462205020165799511014070322385495423134573061,4660951431707867745096526107896865847596362036491133621653304096377079773107555196151125946991775843042304520,5497680695676698866357616175842274641272061332898677472457757443657535035252411507817236096122963860927898814690470502921,8807603649199690506409907087707552120717913522196528562434275392185668555804171821885886517342261465111962122,84326733843343416081889025280516966051386428967258051909999282502936861393724477472253596249419578591384675918347,4660951431707867745096526107896865847596362036491133621653305192503307771284987435906447137505457544284447244,4660951431707867745096526107896865847596362038137442162986982208208469288931616613484418073164835540388913677,91052789640357589852147988503715619287100967711686469952861030819474033750502568132922016402019295758,2562385147830997682067627842708419304078913720529130737660745462139923969075901886596802721171523805062523500370738651664,72151925796941502243122447249533220985846900330390211201540756443643977860743958875568090464648436591241654805009,40891873363220322493805533695615506,40290121040363933245971,656349943366491283743351062394579176883195824336987315675309215583265302246011620359863817614579630342919089662566976,1287211732179449110498473593644954095442969549792879306,7358117004203735527699369305395313574219232456129560470098945454365959325909737725922976792033562366392247098,60277657795739363828300726562109442336417113472465848454146024759073240713048291985506706847374560335281191494472,312791155741088584235669437447300096192600747377475405704192593422032172801251158328928755450173907677530173508526961,199442039594965883384835927923396775348859683865091518386407941050587886070028847865930630,493794873331195915820779088137254030873956769596465901154457570828686245521581274875490832675099690282933568434971617,7358117004203735527699369305395313574219232456129560470057039817740233707878958872610293953105781229724214260,898207095201900064873440307043827418916156760976182980687461124980248411637298295253648186837313396679669,33137992820759042277023149384048060009151941168573335436247881986841712729394150731392439540224404876299651567940955933877247]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13351307623840578536751644906930160468690781190655210631347114109618733351249696847259992993148458675282698898310033400140424071214034381431157837263591240477283832574499458827652272261785758196265494335563384214473310093569508599675696755676046863770867095252686042916629574758051635083926675958822643275839523746388125489441237664681572215825019405169984623907068030012124998515603185224709739697005570620511366212184838596691790189097139763835760338913636279025674812345721096670307988315086505526376666772240237389622971680595981222776767952864539619964607181069369557314741363478671978792561035223340375392791833547607233888978493187596678577154087882633499529539049325327610369408569612845147496841597985524044886167476968226867464660475514088350093258816635628459148027115412422683761668809623108897001653288912558415871568416919357829088717837180008528580008244716169447868904315685691460060497236776557431220826572418017035904421235088294874117973886376171037650915009396151114487858892853006876814818440270455043756614702526334451317729252663644498330828486848026346526161424358546587496282197334429326317055093959773633662179694841063275737174996183106322278924491456822704968266201733594033671938875469613147596890652139068327589615272265290531113839389895313490659858181472500439863286852163968172983980069164956654753504756875874687580941075643791325105764234365799119085191490614241751602631371398330672618851136210640787323118393392438410033466914336884949033420437648022053222932486920985685105874494584149143014563184987945117448260554869668092217937033983562825905799479575458196942650528513916847000578381550386924409546205573325129080969350485671097018317856343795134354407476969922707239965260259602996822270329767394043205764332325578185870030347908871963950544710044178170496957414866330186915904903939995801123160076311670220424743715467605075173188498856192624996092420126885229824242487808183324568567954136032195832044082227571618244605035864036903581581634877426106876408755818589328028145692904648572699122993646043875501915731865475573228409946939832903515716204014772227534921279357481288459448686105247311735469163061823787356383514864003941984263999924886784202054657672670127872656978156121035020877911995649205685088425695421954393305715431885070899671607853145435650042355417168158637652885638732863723635511232590737971311813687718161677067782497224859457680818666395908909659765714231958919483761704174146083560828458977190028969227566520729865797289358816662642515200901821873231801843799605352020354331498100622530117826575071932668409739161915979411176916905237204524932757677965943399839617852239548018182069956149813867748687273178608401837517469778963180857910804636775473368150230187629110167214380376993351901027314868367657554850525336997979753722948760942078995750011138710374222004894143962246048508469772300648819020795333655487640014656530238)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [898207642114713809533614417162513864040433649429877987067509743376493371813611852267110880072176049955888,2562385147831236210405639883434562822295953532277656986872147572446867542826582541474412599131784219183212409237507515553,7358117004203735527699369305676928981943190199618564504319891116600716106953390600700670657428854444715517299,199442161034005540528361679436947036904773614674154634834599229052102887057273160534336949,40989515232597742291961149365972631174912342897569406084764451916045898016214661118228792663886167081888832240271577709651455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27752768231494327788619940398298414269375531230144159066729326383905465039017472384160294961336496480394026744587048496136306417538603252068203109758844246196235194965846568448318631201909837375174238558917566770353482002319992937109379461242162578721382705850588802890995137202800374994957083838516001264208431491687126152942535519863452614296272966180967363053878847738673048512114175777481259833500747569060547012997090552354352246736907625344763797981125973849769138213393848569655291879815043481538645515064645892595514023377744950971357291398719313142693432214965207437753168942116161520811319483097664592240045798788722504712913547795484954259200357153289715097463291448085077979942083192485233973297358460477619541210160471109607323819990764531185899938495233124453466449519922678827234659638342032529124700837946833633961806455710197171200400779214520635817296930794605241504084016426438726752140858632023505220167680417662820018634797593223835993874920634890124051585523970134129392471137446161233734167035593277999354309218315427065087239565994841796748963205823701876914530883331597246816760226366320720401879988664993968243582195466359924343318694382706240497557859175213201653221345797644158987775318931663532590508707979417828205178312697618273824176924936019452061356731792109631577490237505644518404977464083696799299525700846351254717539094040970914408552363370977857754539396708471015227730073278817701847733073504709388635155620017244058307857706246687976513176564146670559871666924770295222608212199922612067748015152837983042020103147362340724684536661764905274621129894035100908581325695746028268507332433069815730280359109363875311612368773689909810392923978022312034629427690804084669819440710647456345344960260554948050705960565110416677469236885172632452362657392826920915966149260970572445916717974755334771372845587414555161804546717676144579686170088892597864892895552171971004921054668792484051277641589684117602835948378574139124302734634317895993685546727270336754149316114431980818092743301856164396178369991468710428387257846026151240924730170441678682093342133491354530444953711732441261497770158914509076491611643585428089342142569424421908479965957710162761637233308855258807181327642133897415668042513822351458771155620201465897232371222763096982399813638364870901964000004438702659249761667426955218886980421847362104933111291756509687551958902041425698291438523273602419161776159667569925354500507404035689247934854249100210419025487641640512497860023853367697130853651843466185654036628980719325777100369436037351938727860271580019707969778529485828867975376943416582697695373300908901545405568118102446788737645320195346165615410909607428898740663855163572103155305588539024783438750939946547813429788428807216533836958849877299219943475722232300071469)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2308641085631177171886985717294269946144272,371894615992601448418451271687478812584236387258608120190796677431582333568702847332838847687629101309226684277434135,1633829188361960518498931190881362570712013659988027448393107667177299175317544690971402413866,2308641085631078129429254663285999081367339,38182514128550852567830741875891125023509397802935365623977855313586647918871478183819282761938303472205767485228,38182514128550852567830741875891125023509397802935366628583876136987186487128805750367705044656159314487906772782,9926830973802845481493301675145880077336863304203235375130169238793602139091650843270279133173824898274174768,330047522103732358644606770,336186547877118951632323391596226096399610035048974763811731112314713828129580802738112389144187251703065853877659448,26937743871005939483166649992390457,16588386673801737690683777774566905795392504113081678299686598387070711358432162562339072552216384,611519768203141123435349784988331696512632397660056595754919540541887279168651351472710267504215329974089,671103600546472027124012877943813977271625949977750712994234539201200971130930322478685210209221691406445138080278347,611519768203141123435349784988331696512632397660056589759838575249010338720922383138815533079923806807942,3022525432914158533962002269238826465858522238978516309690276397790125108758449808601133847009104284241969108929738792898118815950728,611519768203141123435349977675414886278936026944071357627679309055371396625459307528082412426949235419036,5009569941120132083182385438624413257831484601631183583312598704566120692978984815436802122108807709827639223,5009569941120132083182385438624413257831484608214005379771106731838884717164381998530049704222503581866108869,42593822820947485648512517830518727,2661947726865228647803144834096837671070650582477760119980610513667525062844160505097927964055104894265976713996683180590835785902052,5009569941120132083182385438624413257831484601631183583312598704566120694973800444009359535598899225138669566,40292319305015789889535]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 592338427198187832469106633067747722813191676246974208513713454040624099562418763859640139984325532574584575851564311848329356338128407015268330712924029975402383756958643805504999084378501046577279522888415866931960606101754423180474589398537288224562505972178169995570295025687051551156387595939274475941791313157717454905343067071243573264543580530591308810318330477371676527502912842706798464796881222007740454460663964641549407780554620352954226134550252707566448604225056493756071848312747436411395364151873043375312846433727936126603844429352639466807148666838375928797110733421706576075087698599423568321316380350723564240592091621798330160986995265425860921034351696441862543584200465611640961189855792598205028282521342902932272821459094697835198448266751455716507822872649039313131977252652633533084018986765765894772286167065223058128891362831292624723595241628043177383431249102380450131501243535969981401126205341860551335370663444288662250334949983173331401762425764080000843756591368960345126107263347690751544110604565939457803190723463016186768654111868085267342459090532393603318858120541308716611560113052240105478457733376768353823041787645028035235799092672677043014147083847915013203319506325963226650937292081531712770887227069728006919613428830160630233769472181603079346824052029488249535723379574588748355378589247121458547939893456683829309051610904760278989730701142858436211645724546857746196843284571624654222936574288981205507220738634174903835273556673943823159970511353098196930312106557294579096753075804054099950091984211274356290233648111365101418880604421798413052444786180389048881711942695298276909112216270538463490678243532355524031029712861059331483585247216170418729555671989488308108775445152916365842614105925043410407088711234539489812500319781740722841022338191910542550454535636982724904436107007144731647817782820990211067566043307469540819584772230800140385592292813809555134503517311665480768422672562280850963365485338410349898812053668192396039099790414954393403182700227451134664223215074882495641156759576084185299856587558919973127705405283645871830299123854134392243305977998486661092799392653151073204510476981935618233584669698502199441242728495905225075310868570762063256984092872668373392131435725973741315038423742715206647234031763935649252166109703919362070297705297564554972068090115035622785789191749714112880017663558065109345924078882002505329970350788881474963726233856466341118902334404390556712529259951996343253504599137687598232808652782829124775326935485966432119042864668853144856431187794292964025597231921634698839349779637671088918970715908331758484659563618111191314233331397349556548363425790382992534625438215382030581334545791548386064701187031873131629561276416282527049418551163475595157741883373064149712952853535469783803393497162283497514550780321354212325265745239519892533705366471623840694564029724)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9112354639219360506504726749499013476565541045448604790302339380892284171698861785284103307897331,74648409204485000419354221800333459046952196979987376679667751271399386266416815570750322563291916799]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13968876969936672991136944077830558402227087176246532208853620232983591416569423546945877642075071282070405545882921437424482066213797412300525716943615967549467745673164341837212590376160363569069121589360391249009722932517144460983513435091885373998037535981883190884752030547118160561905386476333820492319575187179941011824091180763106246730811030745718034861048396083897103900866213393111507721500489168736672891186919965136697456609041726264375804644509200650206404199194852911055822036499827529678879280841999934958804233168720174676961930923890124281788868077331976425674609011155147977027307800992872461555478873322755716396165078741348064386414114240661236889309267203750179611442580354807405887437092849242444961605225121311590875018090351042949035576454391455520865446096648281645745993563473310416700545494966902897366372424999534867550825723297706856541297853290903240736465464603261461764782135039824528840511463037982136932902739467609498322378327326789478210302637745187866738042542781309775293838788060081619289530794019285607779537835963414564125265313222540047449352491891617296312974759385346301669799077564341136540567771079867643690567961278262778621068542879279112656185014816563561696789155087526535126626357773435234560888784156680640298017014903605432885625460496022292036048360333704709682231286004282999512832348857156534544362635769856765603062728069874928718278689989368220199563244343171290023654651116738026528405751682343824351882180988250273289056309484284839011767243019100269003860554979930363236272970478815312087420680346678466561456263273050795834071579186526413916184320163267014267480974066346310471836428731471924612253627462139716687009600697889203965720293174333919728117561117402152970545808443949659905430420548888446563369200519574100213491144088511613569246317393487153368293087548807707288441447836749144839752791727996951689483736246723356417070154116471683226861008170910747034039906728481561275053317560023594644739558397155519588126269809321097906412553626070795887162378517444346330913711933034223345193382865970428709382308036244146870864975177335735542676030210318384103278389471246563700533581063411580522409414090328080172080572233729068615954713796440668772731612415827526645179945647961321050381696590727193384967455176665651628656290923607318810681636071587555223810304045241315100563828073065012026822652245063224270010207395346254351285090809900947901426519981142367662764040661919349287053058546186769754578759062028485784295312758690830049811380644686775184116091879396774897354921749290042012643617559048406531446559201709184492553501194157906955525884338132789306881422600574681117900856707867942976623867564831151319395411072314454319711173984414483411100917508649972702904201793572206784861458045)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69453588600573953168042393146408585423176914997266732141193852188592030210083968853984751052958837320,620619780107341599813061336035800611823930962881101112094543620412634456886409554092065544203257817682306293569792585,993848155893612550279205731973192873070174136239762034,75759250501384472466548199068479449741536384510301623375886266023662500939839225197242039882069721442458215230068,8478221264718500142604107439998142946445907395375113757809652083293086690626058475510087257533266,620645332305690630040335447183633445313834433864757349519449838060146455392509210332316342650177029215134165390076761,40891873363220765341790477348547418,38182514128550852567932598648365305652827635206157138209238126738442452927032790769249109398365580672748425947996,312791155741088584236503848127408583907963987608839284438806945086844234979400670554542221736581716619416730463218526,38182514128550852567830743368103771620444527539531618832398802768940894023792745764719220259695090210111710407521,568963797815901824352603284655379131786686680020421419067085521929621045837807147384387800964759386434402,568963797815901824354121068837987643379933311218217215227415605376865184513496808518210807124622275881827,38182514128550852567932610584547953132888344186207809190313998908635968790058542043143846011291640202554184412004,568963797815901824352603284655379131786686680020421419072201758914851331173065326243959966993748787833701,4660951431707867745096526107896865847596537282727292264997565691952133134710315942368025571864400210830666598,568963797815901824352603284655379131786686680020421419067085611154385229734446580987160326268754455538535,568963797815901824354060360435105589346467078033800619762160009715280940020498524008971765147394176559976,4660951431707867745096526107896865847596537282727292264997565326576723801984586391446818130825551027296643945,568963797815901824352603284655379131786686680020421419067085611154385229734446580987160416360540896602986,4660951431707867745096526290051729933584128179874616597728218777496355316674550859419582468690701747247754091,4660951431707867745108961252996574500473806783397793581615850174682119144212219093159425853055804620155235180,568963797815901824352603284655379131786686680020421419067085611154385229734446580987160326284150302681965,453161253772665061793776791893527449883440512443772738659640577557819193210729895289685520926040533568408201164073838,69453588600573953168227669535887163490299090689685375924855086219989738207402126720965340773874772847,8478221264718500142583299944629954275290469527548870728419505386495903813755045813648812559936368,568963797815901824352603299480386602969982264446950492671089067191488427369926796138032512492669126159217,312791155741099783507594891767847348902329439810589953988810428196581449542508750405704417511727597812436512538733426,2351428351841746578753508491899135495082600571457949063636154954634634643250275713634682014576023621424289912269047210445558090148723,568963797815901824352603284655379131786686680020421419067085521929621045837807147383649769063428326009716,4660951431707867745096526107896865847596537282727292264997565326576723801984667521085231999475332289759652725,38182514128550852567932610584547953132888344186207810194748356285120307890719783966108092375420110620619457014646,6770976878200507004099495886216416028363246534704786298692434455852238415581947847259454303691301833962269559,4660951431707867745108959795943030475198685938251603687212706664012946635710923616015388489141871588302498680,44045416305798143902853416001714938810955471787817752513363220168858628263866452891441554236318923570491467405070802127793019,312791155741088584235669437447300096192599842751778239167196849703961216672893612819523250277761905337171607692618620,568963797815901824352603284655379131786665287657609084674475731490415224612821676797668543592705250405246,30173958775672046024331201022439244376157176354428425537967915434011990109903664720767,1113222590450969269086954765948543985911287759157144702367531376739202696908747682665866992564685907274634,30173958775672046024383859177044199914592728428417285879822197319226538662732550122434,676067033742863387825907656500228475890718575667216358717973789634352564046341656724540094189784155662710348233944063]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1132725170157160955120022170096113366297259495697872837594741196698045937529986743341304447376481528863631355161268185129147847733505454951312736959479961952932717564486356139212042837080874853380721877529392015905533623500617421896826647470452461403893227667101166604491793674700367540219296841319058294696614671790646973495657339355653279919664757961376606151184305208600935827622397859884014330093193933685031894003042475275739654489510409249536857391386971371396026294961035571839564103726412282439656834461423851936664518628168254455345743575743382645768893162772657058393876335571632568260703716081358150604745381332978575293888829680805176947209583251093321341684015511538776867634654947737839671416687171644069722577803252516315837128560731306635828679654941948386488737180685587880512531616129310954575498084087532396229172301899247626338892850578991559714279075812648818426320277501698875605472991921472720165386860532420777399929063076862648834773634271910908725896983347373076613569837665435944862885051793093484133779635185791930958266489833267576805118111602911311191642836029733941299113029135673808444489437767913073705826704498750289435089695486850776195013002138249715058041475661545482399296403963295942298345686854810088334902870808725834285170196132846864105604405313117395647103507010459945371534313916467735412805473943965227176679875152641514388701041948385685439868459923867171568458086183925852065332600420141556080874311309921076056820433210837404166351941927664621934830188552406932088065122587400315029004351230659188582161201640816145113537235719334229085468509052306559622662657154940415799339501419608716071146213881122236631157528777929241290761562845493203711706399532214240104967555374857759082112480274987639514317032284135872894277255557184428537750821039763259961477252491969379778949558269847037057923722975570702603334841618958815943235927991794861727480364842753285566148230527137115984454697994495153089354541816228481790101404382240103424111201690681562879650027695214861302080491724833044523743474086207723707194495517375511672134560960050099225963749656406458101365231066662852239506682940379527488278952262360579430825210020737006500727535581548108967727453152855655416130096509064317132975320511656467921665663988879333388903191311335106093553624528658896161576474263937121176875080317337322841353317835704463983622756154403142960003841592863334839891005007580274273244840073587588611526874800234747625147315718373198442185766371959489565492523427614899673364528782858708290107994967381932893622780755207185981796738431177778614501771426616384259382618098673239600527872255772641661291782246406616842966044525675801263302018584549351493790079713184038048918877671496190104605988892283689358398782597279181518727638644333712107442487764419056881583701455500918340168399427729119352350153222390231030591926351893553104057837413849457374575481421349132008199561443383366513110772536145690568881294086422269926140510902944328259234676)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38182514128550852567830741875891125023510833420101978234860082094811005346590186965196943777114542260796430330914,2562385147830997682065439523859731119374040986491611418119414681445151814018546267528790672634781662990196814245076773935,38182514128550852567932598648304597249945029006001822749559447772077471783041611559401018762374286611917880536112,312791155741095304291583695604933185521092194077460569986811685729822819908089145745999816312468053855430539078642840,568963797815901824352603284655379131786665287657609084674475686888924827145729125200365333487444398550171,30659625998728478292061066499145145055636670681037103164102718844986406929327048633502,4660951431707867745096526168634924170138655874748162172435596947725735911995347442804240180192958680435633311,30659625998728478386489993034424102744881099219863476773468508341773185096984196033704,138084353950979722983679660511812000335207711396404404559113353775437481874906102789337729741549219190,1034939119228436288462284119517737713379567271007818496990022525628153915816939092405655809528,620620080775840645785502517615563890275580049210597171175710519986803504393656909840065080989736215012330016843345401,138078680223192346529698810749112210911504683579335804705901401164363230192555953050702605611756170750,1731606915226015848829240067789792563662854078259483059278113526070490024450003618021549813247]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1800622124115069122669240451925225678942856667674672482287465757384023748027936314288509558161031683715576611965650918062912538835746773137165647654121392078380690877234974280162937314786358662701713108787329579781822897610387656569632899969456743890479698877867654410494350573307109100564133252817016738394655245745840269963947168080027111885438482194025568830681453950268562470117502497729484084456258865467551235858039575860663572808521875975422405372328989315545762912508465751315028829321357924981380214648828675786912082237476285018770951260876950439400569767669925105420955638285130875992127954259479081159526476411870545238794027584364691602390377416623153845712573566688145464869375244292133744650831651256245125768288411056827093373474223782771726022860393596274603043785007456341220574468624088099267808637377950838948906120694999438787199086093310418886082168112299843021175912935203663409410679103017271262760023731819558730152728985623626863219015298980772084476771785221113527464912654594927671349176681465985808061536197399703558931457894023312297746081963496146873013301049554961290140624795378911194920248137389495791692595814231974817025513406903205110633963282710293509570383641183765370679370051270476125291382027779365933577192250211343669930461893195849227095842515611245905011046001348718318767352789594662158728766076940871236649311660752939721695567852470952176306582609120241892709260405948506839312014060891128397432895324699508222191183781050866985120643711227001065650287544728310944559170042606426139721714098790258215079648907930483595740785739246599581497162639411925754670143563870820251448450920490019544131865006050815205523237671175762721877291471093563472216955879598314515321396524363731248098952205516149589193586153543781617209049180249318108177887732649262570196584396821474830344905985467714929824042532656798059392879874703222867907915690363969837400950931342908607212329137998496758279679552901284094516364105200686216039611912359187427302856324636905840635060994008430606217929916906732201931367909640239834205050040552836713370942340554764554421551480163990751924628457440813449555247517631521996819744366840256326863167957963157230870144195951779482500863245156795649212006262975742353672272231529769240179379749524316823108368412372191872908791096008614325477660077934847778487614657779932701306038111321100599261321867599041439023513789201915046847821268075509772737577938340067873940490625004589775419480326211073111454050648126708516207211285332743332371520152991313030806585704620669433973052089665713939344093631778123154094985033025551815508665119623301365382440200687848248025023332328593900591853873706454449201404484428191549386185864436080050181252682788164798009074367686369756022543155479961972155982181703782053082442851370245835106684713012351374117693074961096234337417803339924309)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [568963797815901824352603299480386602969982265451482929762188823179085268441224360748044521501338099625472,72151925796941502243122447249351117986665125032179296264498528675874636318800234781885621348032196319771405430274,568963797815901824352603284655379683953369181281594335983971794871723602379567767255135432012751538597379,38182514128550852567830743368103771624968208192050073580250723277190036219865585243921183571024105392657374752266,76360514105272211387569656697003735346295928577753303613128878796657112389646992342813399196326482739889979895308,40891873363221060489695656701373968,75759287204082110081225875592272966453246102231418421155216749441874113224545860578333673345949716913338494070378,8478221264718500142583300717679488046633672687138083760070045250331653047601750695068043648806509,2562385147831052732756653634395612655788787253882225665039417987611516790663534867707669039531133419412724217216843755119,568963797815901824352603292069692891862628890960469015189892205532926747069744560889189475110213243743856,203420625486244177295209328762818077146352275261483753564086656537343249375334052350144122,3742630126797909947761360656633926282082226519450704527987010450570568171208846971,34401264526974030852446775298764412,34400779250851853524535127854820989,3742630126797909959288329227834973479599705444156132784516923655447441102297378430,536890516940003334767844462983588268427420355197667956621886425464615559237844749574280615026037128547046267446996607,8000292136371185399509044325138803081189686283718567254894922465834663276537392328309227009170249425205964416,8000292136371185403583116277807775253726577645727380703996296856931818975602671219498001577747128594538278529,137805273882594469857041888755268833729799464502536889553093057997252455755102518045861021775183326854,408833996801721272679962871780865884352725804328881944547395719599883458395806822644529136346616601994204800155233930,312791155741088584236503848127408583907963987608839276210078734241320574378252621981688733908018327441887896342212235,3349168101799700665794255845628853324617529789062200889732265734962263250841498281435516927532603523261894306710023155340,2057532671439533628965896528200987143985996893162881059864643357663735055665417705063619767951,4660951431707867745096526107896865847596537282727292264997565326576723801984667521085231999475352080968953489,691525556414523753890062488331966782484117,1959754944575478290488103561090302913265000399987437458811613774330931812287244239365292699292,82525878736787793704432359702802638553203054298515790587109906630583111133783099371213402242196472602865169084061,69453588600573953168235080229598351726806199355325575220228804168341039971223844827780263772810227367,69453588600573953168338858890681629725371865091076140598209023419945556872228823790235493422868836008,36835133924359249272897684514320044,69446368038888409117112199645155577233281128497306983731126353753218904479305301674909815231790464064519808331437,4660951431707867745108959795920794774568413685500037161654053386816170529234627107800830329350685506683383470,312791155741099783507594891756408853682390908378392787747123501052292039368357718180252871345127242987881016840007343,1400961865891750084465633453931906457913357092866272944,8807603649199690506409906662570866250572356822883340624490566696479543089575815843368406404884150554693054129,72151925796941502243122447248986623007433632814825880208978731452965759428816396634272140163537805362465429630642,8807603649199690506409907087529686424950591086515632742135327524506039132231336117202371035269462943332413107,72151889094243864628509956873268029736656632972291229247191138679459461289968134764849520162095811677211917921972,312791155741088584235669449672500986487813437854471783164197355466394098585020404586424366331829193448376843838271158,1616474897332565028783948819364249551991820905653513914,6309029071840850276874872033285814211116288080102788383490571292159675,591068576128544786375659087866683872879537647831412468292579170319196102245099637246991558257485735156928117884432063,4660951431707867745110949088866433920584868510600004796067745982279069579034014951493423969255317961351212736,140908472136508112428085516793500053185,44866987882458292791203556962348738,1419778842146258639355946394718886483362724167695911790738210990244459911086502633570411458824453400414110709723735894121007613587146,4660951431707867745096526107896865847596362036491133842347632873310081932737452782794934815928538597544799947,2817204367983149311344337862255066485509503911609878818422220042489124604979191329574609560636394860350377684595667501227700981444306,661253098997373405133625472422410910291517884030301212262131202976545215644899233180723867402510705542462717170921171,30659625998728478386489993235462997777831550993408436180448798529266110516754061209300,18418250380649432011517205115317975,1137859782614925112916348943251774136390468747228631371813903730376128534646582153069741338092345611103964,2562385147831052732756653634395612655788787253882888300116553943711145203635515398366026613537640014448731069840890113757,225985959915697976704659801377532423902,75909593929379635407745616202028236054216495299183894334692006280390318381435931115222077397470987556872205217505,4660951431708034627252739517377892603629632433614195529321620252926698124914488252770030057492819941276102391,43962784309699362846336906489383003035218881914697211478595576765037904475071327580641942322278276905322090749004811971178233,14185323849531521848441377455513704222248830098505665646037271966601873881844245662303067446554365,5797086301294947793175022385820983709740211085863274044449214295486210,4721249418036165545981412101412293676676288686786649997598578443823142751543906263241924655662183734562189112603745464074,154930280591453636606429197730128927667688939204363,10348711020580945146616920035638465188976668430,2308629782568823608051042810886903964118800,60669120781149981170811736658143068284333162174370542426107665,85177721222003198161236052660002652298736190680110834828193559,4660951431707867745112938381826898074624673356570385658995179191737207401466759758326340826814944075514490655,114581359599119096695911596258411687630956319035218861289774646444728569557216347277578832576309487532789884746424573507101459081433184879846548069003050,35038548908552418394167827689409942421562692353607260769974892700920218070491690670927825414929982302641695023934783879229248,409779250338131095693569162308481665578755206644810345535834959686,7486548446389409397206994993140074661342111697559120901883206318366029816520121359307496434418348945882328904,341202057685565591434323656989408194036800102585211373369910180316587331274918266590114236317099969443528157151717067210130304842,69453588600573953168042393146408585423179727236935881381576970028650044286379319796253491944891723670,620619780107341602000478942958613671762252725922536404602068732761300135161469198570087378220254874620303160352288693,69453588600573953168042393146408585423179727236935881381576970029979596879970235864644669064305815531,536890516940003333674219100589595022162918085277159688145890729687626250853456948229998850113712527770830573091794943]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 38689281924465992859261082895308849893300081700450382720409339441493434102401819293566532654331455469185013637412180784736395602529876003783672988400990829073903177342679597834740709765670694881329659985833999010283935921370957052624440990459567629498318614617133156200314057862339404547181320790276670520714486153162651910664065696452737392195066458032317549068906483884806167033579701583358971197517068564724478426030586219560947863024450641319337284275791109960979893410956929363457259215964183724242079449805540622922606790019098167209528916618553594440511886282942825255468907220055032924050378242063970631309556093128519973994029047185003903387959962660103236349468779454482334386585904538267504596798331306010999324279003543972077146854223014331060621463796008287278171381434101894777238668993903208598472030909304161271145232849334872136909559852830435504179991130168475019268170898310842489411771651169141459522714798988260840162243791412208971279258979383537235489392391294995087379848668041501576681387218954418182396426018357388027551608695933951854848748253339425333894265066408503469481555556040667587762240916385711786582078343021428815008503725867040002652728051690798193311880595199335330610917778410091184213141670669435391814908149691679311114137693736665243912284727263100990132140950827582798565172583646033301363425318487546807180666668173296531629904475527908396688693690988539857729970515963903208227687960756693192686459546261180675091996636210032098131995988798762500367363413950594726458472182371107444957061602826464256071566613247845211348868149420885019401737457280468277558442235624073852947635690643392996381782192643878557982603091222996819677843825815006664231634159933937547407154381060091914427636238961643673530803740966311510240811264214123820288346791168428911894708876816978519435641316657438396007184692361314672511443427654872986996937520598835489776887866696443142399764348457430631911955935949431988735636400146679448142764841735221459083763394280673455277074133920577596655945372382000642071989549805214292269208825223048463521986979606042548948605714442948871808802588792105432400408559946640183336903136711865528146382251967691880653553706305479984082127475702556901840901612267641256067581574979492954787563272295317191226654062373791814920058993980794520762755262014121814020857318542844177829297578377085894197843031141613640521105953796011998750111157694445370824024348752064042901498040341632804990119786475094288724072534175655958993812427101714547986599733932487626911324469876971755515419512118504732558668745225419931068225129743003018498842563704874306879423283729437675009780384725102980972332112896627170202766684127495571562953039956124953575939425389745267515889851985599054654009744800148201379097785727172658261624069835944861472400681039536452727842972438648983194172602846164786784702160817311100401513826002099309933873699349774070512228267344917411490193634993427999141715518792791690258437775581863475327074278641968105347736208044143178161466815528941025640754333276691833706233223943086611187137458132887010681820250703447913259950609511020621931802804128986283756861234429160083931562190983615227054595422264888457700455232485939522890)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [95753019439303290830673889747850629200140863911825562863806483798768379062061752780896433302562076697758007291730431355645952845149503385929664660877513,4660951431707867745111945495957047630596839004890501180784291509371496821140971801095273342665690463391035853,75759287204082110081225878079010632004186821769390692235384784880054941122236373909696682814924272051793369870799,1034939119228332536936437981522211215245421636654971262529448134771525661462644496271895802320,38182514128550852567830741875891125023510833420101978235203408993393596775425621728635352563350487404643327521267,4660951431708068002050175781597930025291624650367537361420708510633156692981812875170878746944834852788220407,189070742638874731212211690034230103699069391982660104889599957899301719988088264693918064210989775117447725839072283324863042384687601398271]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 619416522444684364733350643202591668061969535322202153971576819247530606574028168606407262552161236320621273207028026887371187884497059549039302149929560781540082885757078380080945279221609175216939025870657023535061397374641250410644795334439033829084011151187383182124978408168061852374750311840653578645366412412760422024430496152582744020741780341353738666287440036560755235637476944225284732552324569638253272160092278395044294989313466883100241085117434000982677862006272778493369378802324534474163064448287025611205572042128034871819562210218924431606650650367338383623164474059296420543673374097640170915936290979422836022911929968305700914461142959024621869885324045370669873742275304771567039626043105976322577140831280217178933851759885242941966070992235886333142242036815338895372030760749722184084408743900816813905601586131101529772238752109158048689675009465148411974065078754735866524095760851514388891881414946675489432359309398839440126740711270906131488298471817213564235263335240638516023012551390301267753288644437533251271491996503541006940595408739886088257685508150724859585367324424224721212463488553631340493288919155976904914265221634563250766627854521382750018583629190488472947174499528782373167418661221520625874759198357183067700085682401627729773752782601401301361620765313028661632636669715907221394011423082494329346555392306784656738390946468497281770924199130356002242727822570712137365145278978109973309027504466320497763777905258021573747740798852886704979876530377792267122966679714906109547092284234406940608275742421322920996836461637541031564346907113613344962078956384045740699575118130489539055292244875466878504109945748279552912322200846233976609741723364941827797613958804917745624985852397136732373738875126738790445248357045857364440562630834406589151918362134480036292944877157888359818703196142856626061915819893418962464462135373280043784950668956571130893996162843622665142307050722577442289999364834124335527287473340247367844781905397246317566481901538703545209465629074594048088406910303009761482798233890273676076349251168702375657684921899160635539298641896635331037008502577193306178877960498356933278401472740518421806695171960521325535483518008421874075761199285664461983884504743241466961814759892500942398440136593847369436852619359531493371218689333307993402408643595159180421646468248475429888776595444963997899844252343641259561617028754488454761001641542060031131034809384990308861995792907220943616429220201672363485262950054187676725845215261864673020079238379187828949637900858002746568646999720756708369704739530667148354506997781023423482241248908007954251253508940359212567110018278725021700678825390984931996311703889548935823505722420411129518757137889870170162750706727243245102063367743010680913498799816705404)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341702677311637748777041285548736008267946575382923026795085372907348652612317721511]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 424 s17 12800 (Replay.Compact.unpack 424 12800 6546922345007260456557642861247066917262789811621099368542283086870754661050637965399899756941441681099990960608674318265327468712015405666352654500692063878439216737372494096407644796296725170707578057740413073888587745827774990084083007814854362340276617345783891540610214346482249690073176136904336950998286058473306270082117081317652733975631029500670617333702635775505023605094172262864959023093008068299213058000238916755347431132647142153187804404120038658019899021793193662705048426530478418473894778198732705607309935271408744096558225632340252674502867729465136869714791047058720664027052607064162188595758782581060404016791169980504847914000993055903939206893317933464695921615020834087083914520642541332334141206013119993268705191066333503622188102305636241217776924819893094909323242593110554531357938074478816866545150144280158841270434673681811681168043211027157188740245196457866187750201242775070620324652192482091179601316548357659939680637180186952298675662072364032029398344962916174428452210438803127958706346689739589284007974403224554696201360711431878074070605311861663478260113556991931449530159654240650936581766848258907138223778199061697996614962523192541631665357390493497182329047094706078191368397294087080445684251926740924983438199498872548789350846853396074776382308523807057276058322310929573067968070441891628354775800401032106090342473162037179744955299819596498470459614118253708171542246653168128717808718114041898430957987938702438610441954198789042044966914483859215146355412200400148656375966270993454506329043129819814414029745649056018896863915953689750626655331459437595194871251994784555317625042585739098974902993774123546618590953101726594639740980577731961002931563999613244363681562046847507256772389328748517556330157777040444956941653601498712287784467186046289034765333655009276854246480755334039380036652866769388476795457705077775413032045702110830281369009592067504866639735349778449022609075527259475638795472307684208328810348414246976717726453625050485662195940668156102725033030255776578114437757876055184534821163612187954930007149475734373130229022757411929368828493001389448954754438353320095161213321601740464779673539204244343247825656111266433917251211691663360702166386415321970727669039434334579019922039381860494640820)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151064761179411144658486038267583689300838543569369969148754393122996232 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13223
  rw [show get s18 13223 = 33471151064761179411144658486038267583689300838543569369969148754393122996232 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151064761179411144658486038267583689300838543569369969148754393122996232)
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
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151064761179411144658486038267583689300838543569369969148754393122996232 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151064761179411144658486038267583689300838543569369969148754393122996232 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
