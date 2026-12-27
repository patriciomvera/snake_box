import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 7147429601283))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (.fork (leaf 21441483431939) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177)) (.fork (leaf 57729259741193) (leaf 4227337)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 25839664226311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 43433863667727))) (.fork (.fork (leaf 44535522664463) (leaf 9346855575561)) (.fork (leaf 44531361898505) (leaf 79716807745551)))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 79716807745549)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 64327134912533))) (.fork (.fork (leaf 47830433718279) (leaf 31338296188949)) (.fork (leaf 48930482233365) (leaf 84114854322197))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48932092846101) (leaf 84116465000473)) (.fork (leaf 35737953378329) (leaf 85216110813211))) (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (.fork (leaf 33537319477275) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 18144022454287) (leaf 34636831121435)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)) (.fork (leaf 4227361) (leaf 4342049))) (.fork (.fork (leaf 4374817) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 31339772715047)) (.fork (leaf 31338833174565) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 31338833158153)) (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111044505637))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95111849811981) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (leaf 4358445)))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 61026049810447))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4210995) (leaf 4358451))) (.fork (.fork (leaf 4374835) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 31339772813353)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529286403885239795736) (leaf 4374841))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956079))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 70927023349823)) (.fork (leaf 35738356260897) (leaf 70922862583865))) (.fork (.fork (leaf 70922862583841) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 48933972287557) (.fork (leaf 51132995575877) (leaf 4342085)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 47834057990151))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (leaf 4211015)))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 44535523156041)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 50033618231379))) (.fork (.fork (leaf 63227757764691) (leaf 48934106603603)) (.fork (leaf 51133264076821) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 851768033450251791294456725528)) (.fork (leaf 851768033450251791294591041560) (leaf 4276569))) (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 67626072629275) (leaf 53332555767885)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 861672762837928402911926845468) (leaf 4325725))) (.fork (.fork (leaf 4342109) (leaf 69825498701911)) (.fork (leaf 69825364451415) (leaf 69825364451407)))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 4366867)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))) (.fork (.fork (leaf 4358501) (leaf 57731273482279)) (.fork (leaf 62129454243881) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 70926621089897)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 58830516477995) (leaf 69826572574827)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 62129856913489)) (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 64329148555315) (leaf 67627683438675))) (.fork (.fork (leaf 67627683438643) (leaf 64329148440629)) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 69826975162455) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 70927023824959) (leaf 69827243663423))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4571525)))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 88520954880137) (leaf 114912455172233))) (.fork (.fork (leaf 101716168220809) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (.fork (leaf 4407695) (leaf 4456847)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 119311441272983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)))) (.fork (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627))) (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))) (.fork (.fork (leaf 4522397) (leaf 105014032031895)) (.fork (leaf 122608365592731) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (.fork (leaf 124806583574659) (leaf 99517413499013)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 106114751766673) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4571573)))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 135801968418967)) (.fork (leaf 135802505322647) (leaf 105015642611767))) (.fork (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691323553)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 4473285) (leaf 4506053))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (leaf 4407751))) (.fork (.fork (leaf 4587975) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (leaf 4407759)))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 1148880899717676649354309533776)) (.fork (leaf 4587985) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 4473301))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 4407767)) (.fork (leaf 4473303) (leaf 123709622509781))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136903762026649) (leaf 136904298930377))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 141303956119769))) (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (.fork (leaf 4440541) (leaf 123710025195735)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (leaf 1188499817268446144018875940960)))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134705544192197) (leaf 135805324288227)) (.fork (leaf 135805190037703) (.fork (leaf 136904835915977) (leaf 136904835899593)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 4473321)) (.fork (leaf 131407411962059) (leaf 139104127639725))) (.fork (.fork (leaf 139104127590573) (leaf 4530727)) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 141304224751861))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 141303956300021))) (.fork (.fork (leaf 141303956299961) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229307)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4555261) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1957999))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 98416021889041)))) (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 98416558759961) (leaf 137998977949721))) (.fork (.fork (leaf 138000454344751) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 12080021515)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 16912449547)) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 10939924496) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 138548129792016)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16912638076) (leaf 12080021539)))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16912449571) (.fork (leaf 105565196386356) (leaf 109963242962996)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 12885450816) (leaf 13087801408))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 16912449603) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 138551887888456))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 138552290541646)) (.fork (leaf 138552827412566) (leaf 2236427))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 2727947) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3285003) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350667) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4137099) (leaf 19932512272)))) (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22079995920) (leaf 22348431376))) (.fork (.fork (leaf 24764350480) (leaf 27448705040)) (.fork (leaf 30133059600) (.fork (leaf 32280543248) (leaf 33891155984)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2531475))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (leaf 3022995)))) (.fork (.fork (.fork (leaf 3121299) (leaf 3137683)) (.fork (leaf 3285139) (leaf 3350675))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3743891) (leaf 3842195)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4137107)) (.fork (leaf 2236451) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 2727971) (leaf 3022883)) (.fork (leaf 3023011) (leaf 3285027))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3580067) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3940387) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4136995) (leaf 4137123)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (.fork (leaf 24764645428) (leaf 25569951796)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 38 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 30133354548) (leaf 30670225460))) (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 17516986432) (leaf 18322292800)))) (.fork (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019913280) (leaf 24764743744)) (.fork (leaf 26912227392) (leaf 27449098304))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 32280936512) (leaf 33891549248)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2433219) (leaf 2465859))) (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (leaf 3580099)))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 22080454728) (leaf 22348890184))) (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (leaf 30133518408)))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33891614792)) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 24764858446)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (leaf 30133567566))) (.fork (.fork (leaf 30670438478) (leaf 32281051214)) (.fork (leaf 33891663950) (leaf 19933069396)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 33891713108)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 24764923990)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 34160164950) (leaf 18322784380))) (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 21544009852) (leaf 22349316220)))) (.fork (.fork (.fork (leaf 22483533948) (leaf 23020404860)) (.fork (leaf 24765235324) (leaf 26912718972))) (.fork (.fork (leaf 27449589884) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 7147429601283))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (.fork (leaf 21441483431939) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177)) (.fork (leaf 57729259741193) (leaf 4227337)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 43433863667727))) (.fork (.fork (leaf 44535522664463) (leaf 9346855575561)) (.fork (leaf 44531361898505) (leaf 79716807745551)))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 79716807745549)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 64327134912533))) (.fork (.fork (leaf 47830433718279) (leaf 31338296188949)) (.fork (leaf 48930482233365) (leaf 84114854322197))))) (.fork (.fork (.fork (.fork (leaf 48932092846101) (leaf 84116465000473)) (.fork (leaf 35737953378329) (leaf 85216110813211))) (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (.fork (leaf 33537319477275) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 18144022454287) (leaf 34636831121435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)) (.fork (leaf 4227361) (leaf 4342049))) (.fork (.fork (leaf 4374817) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 31339772715047)) (.fork (leaf 31338833174565) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 31338833158153)) (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111044505637))))) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95111849811981) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (leaf 4358445)))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 61026049810447))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4210995) (leaf 4358451))) (.fork (.fork (leaf 4374835) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 31339772813353)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529286403885239795736) (leaf 4374841))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956079))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 70927023349823)) (.fork (leaf 35738356260897) (leaf 70922862583865))) (.fork (.fork (leaf 70922862583841) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 48933972287557) (.fork (leaf 51132995575877) (leaf 4342085)))))) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 47834057990151))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (leaf 4211015)))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 50033618231379))) (.fork (.fork (leaf 63227757764691) (leaf 48934106603603)) (.fork (leaf 51133264076821) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 851768033450251791294456725528)) (.fork (leaf 851768033450251791294591041560) (leaf 4276569))) (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 67626072629275) (leaf 53332555767885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 861672762837928402911926845468) (leaf 4325725))) (.fork (.fork (leaf 4342109) (leaf 69825498701911)) (.fork (leaf 69825364451415) (leaf 69825364451407)))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 4366867)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))) (.fork (.fork (leaf 4358501) (leaf 57731273482279)) (.fork (leaf 62129454243881) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 70926621089897)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 58830516477995) (leaf 69826572574827)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574799) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 62129856913489)) (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 64329148555315) (leaf 67627683438675))) (.fork (.fork (leaf 67627683438643) (leaf 64329148440629)) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 69826975162455) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 69827243696187) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 70927023824959) (leaf 69827243663423))))) (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4571525)))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 88520954880137) (leaf 114912455172233))) (.fork (.fork (leaf 101716168220809) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (.fork (leaf 4407695) (leaf 4456847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 119311441272983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)))) (.fork (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627))) (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))) (.fork (.fork (leaf 4522397) (leaf 105014032031895)) (.fork (leaf 122608365592731) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (.fork (leaf 124806583574659) (leaf 99517413499013))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 106114751766673) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4571573)))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 135801968418967)) (.fork (leaf 135802505322647) (leaf 105015642611767))) (.fork (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691323553)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 4473285) (leaf 4506053))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (leaf 4407751))) (.fork (.fork (leaf 4587975) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (leaf 4407759)))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 1148880899717676649354309533776)) (.fork (leaf 4587985) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 4473301))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 4407767)) (.fork (leaf 4473303) (leaf 123709622509781))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 141303956119769))) (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (.fork (leaf 4440541) (leaf 123710025195735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (leaf 1188499817268446144018875940960)))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134705544192197) (leaf 135805324288227)) (.fork (leaf 135805190037703) (.fork (leaf 136904835915977) (leaf 136904835899593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 4473321)) (.fork (leaf 131407411962059) (leaf 139104127639725))) (.fork (.fork (leaf 139104127590573) (leaf 4530727)) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 141304224751861))))) (.fork (.fork (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 141303956300021))) (.fork (.fork (leaf 141303956299961) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229307)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4555261) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1957999))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 98416021889041)))) (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 98416558759961) (leaf 137998977949721))) (.fork (.fork (leaf 138000454344751) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 16912449547)) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 10939924496) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 138548129792016)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16912638076) (leaf 12080021539)))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16912449571) (.fork (leaf 105565196386356) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 12885450816) (leaf 13087801408))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 16912449603) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 138551887888456))))) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 138552290541646)) (.fork (leaf 138552827412566) (leaf 2236427))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 2727947) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3285003) (leaf 3285131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3350667) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4137099) (leaf 19932512272)))) (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22079995920) (leaf 22348431376))) (.fork (.fork (leaf 24764350480) (leaf 27448705040)) (.fork (leaf 30133059600) (.fork (leaf 32280543248) (leaf 33891155984)))))) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2531475))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (leaf 3022995)))) (.fork (.fork (.fork (leaf 3121299) (leaf 3137683)) (.fork (leaf 3285139) (leaf 3350675))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3743891) (leaf 3842195))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4137107)) (.fork (leaf 2236451) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 2727971) (leaf 3022883)) (.fork (leaf 3023011) (leaf 3285027))))) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3580067) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3940387) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4136995) (leaf 4137123)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (.fork (leaf 24764645428) (leaf 25569951796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 30133354548) (leaf 30670225460))) (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 17516986432) (leaf 18322292800)))) (.fork (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552)))))) (.fork (.fork (.fork (.fork (leaf 23019913280) (leaf 24764743744)) (.fork (leaf 26912227392) (leaf 27449098304))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 32280936512) (leaf 33891549248)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2433219) (leaf 2465859))) (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (leaf 3580099)))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264)))))) (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 22080454728) (leaf 22348890184))) (.fork (.fork (leaf 24764809288) (leaf 25570115656)) (.fork (leaf 26912292936) (leaf 30133518408)))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33891614792)) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 24764858446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (leaf 30133567566))) (.fork (.fork (leaf 30670438478) (leaf 32281051214)) (.fork (leaf 33891663950) (leaf 19933069396)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 33891713108)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 24764923990)))))) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 34160164950) (leaf 18322784380))) (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 21544009852) (leaf 22349316220)))) (.fork (.fork (.fork (leaf 22483533948) (leaf 23020404860)) (.fork (leaf 24765235324) (leaf 26912718972))) (.fork (.fork (leaf 27449589884) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,3644650234838872628229737811970,149555675439302476629079998582422769681,244597423595542238537108102780661698580,36348583872420101510567642270797847,337644439144631823594504201035474407450,26611551472501694385986224773140508,36348583872420101510567642270568477,165507141555467198564060945406833201182,29856964834787578064664681736736799,4476666847251496850742612987936,180786690887054981592196098807461842977,180786690887057399296261342489443831847,334986226631124635566015799560618381352,149555107611017002656281555317992886326,22068687851214777970012097658523706,204715716399240931661029344854877540412,180781498580256658232740009300354928702,43567269502090665129625028923592768,1366739490099697801733747252476442647859273,4753999269073820604872522731638,3169205089899514502266808701047,139864739960,271180767299607057586199107654264819834,334986226631124635566015735788138664059,3644650234838908665822849798268,337644682622678749505226878858565652606,147387617407,42269670743487100654289191162679425,149531234434,129667010691,146314006660,139865002117,149533528198,136650199176,129667797130,146311647371,146312695948,334985983202574757716887362800646361229,142013272206,3644632100508856551023087980687,3288099320137791868688260272272,3288099321908733349556975440017,3268289863133344097525284802706,47375869029320258097299,212692057929625910616795628322530791573,6154882267793533346930356730734165266135311712500276596888,165503733912548318768011936215374139555,26611640623527778859129845882032292,220668398984603230484223859161219600551,20202993461656632660168403024515247,196739374274607258476056057037340283056,25962752021863400093072131648688307,25962752021863400093065534578921652,36348613611995264012430942070116537,24015492156778941693797094019338426,1644360053834124851057981014944967000494267,20528264717921630841987060077301953,204715715834702797636837746145349112025,112546911607397776044286712184767738778019303297243,28052081036439413030580962502482555482554292567971329255243562817017909607,20528264767484933079011445046907244,165503815042186733374693632004379283823,97708643541792084438637597717119275379,209004190203027195483829063202642501465242642108880671530757198202,30831758462400725410223732161384850,3356883635348602099872036328864472205021638199709945956305286988042725,26936109646286007343011323707789798,1807715528376092308027882575648795357778408,122494518809113386143348760055996673657898217482415964387119861801023118417580803261409398930152886783]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1991748475953997357869343998630734988349777710627793106465354647157346544191731090999878715952625807054408463862379397494314220440525560345700359336500656350728240736328759725376554661603564066646994773224121672148377005001046615362938649128748924651481111425028666286462429259293526707010893089107083114372560074966685743267050958118358049351897607710712477606207315727632770588216526952003044748908011329990279823433604158703028096054161281238257614443348078483083778477819884087437534117225246238119996571962268852935491958072912659966244126623343324650455464916154423249152672499972169736944172310649481848775138529665037030949411243550035546807451971447860833472542507430757701922234152333781875025817533506899022340600157243070971423792514152441153351223483507793728472043417628934923320067328122646773656723283031718097116172439339101625973442632903173891102515632310111922942335643209315731207936129229703548404984138998973200506849389222508821935520983510637289893293760622602096578852207948551992505792082275824850771309008656216321736435990651581908252031591312620288264193229581101259826255832521542358650491636465456672644108906813562257094830509610162470250634887712075822666328315935356343375446446600164272140902414623001928001871193652212722339858455248801400559354576784552825089600537384119813896216527520395516808126507000158810163018826524407211534112711901671499123541146349356129386897294060513457352683537038541640904797300401126792988487256289002437163196084437359997330462254400613930357417493184829699151639973162693952011468579250520429834501322088304816751926891699922979335302906689056741224178691400436867158416065894905625737124775241981657362671529454410356454538424413700568915551104926564246758653403901740107433071630064746045072473493643545286544170328070941457181580826553512720233236958761496562568130746739902795742678620058536286294079790913586230688971511684578787936163426617429738499725854946541073934081173905857080765679346510678226983735148699062679818413739093478413800165147122783522227812570420012407107925045678093885065935382626315016979550172666358343374810342631692754913949818718113236283793889222762394256890918930321613642070368055375733754370607263051810643500954888083391880842178888248944821797836505090845092268330961281504791976593012949170729212189528796664766679153295104865519234182799391276295786159857109160262213979056201383636390556483712313140872857383722161934283271920477485276307748858530388541887244714307718399139066295142080403602475286194887821944266569594897276557034874696266860198685777277544866343351051431775202324026100778232829037262495306708045458821388367199281725308015212449938634603899038913280511469897904071050849183550669863029487013998507374570056442547393455358661302510249871734945646773817363567114394815978750400380066020330728346595783354449239101266691892398297391352518022870985229091832380236196063283873703293335643350090312702673863110123243818947790078117668345422299837759371869261935333609505576060404558851331214888364101458862133618770562432682076288326438102)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264532,24989711368122979023220606944547362,751328401830199965595201289394025873053751355124290218,220668398865760987745790957904384791258,43242750948432238402841872903017197,180786690857339584946068513693184037625,29856964834787578064664690595205890,29858083935000943687662457752916791,271180037251692689122488069898568995640,265862476172014914599720371986606068542,4753999269073712500876392764223,297767842154862020708585894520412967745,16414655235488411468259922763879513457773941576,29856974723800044570451421764784970,4660951431708368403748095176721478782369877537640521695205793701446386935046533499571513559739356164224488268,180786691213871151963536491380830638925,289791500822561956476607493682885169998,244597423605431251003163465779297948496,22068687848796335998934887491474259,42594189297145527381072347183256405,1644360048722908113336188652890461175059286,29856974740725743986883371311043415,2269384412978320175602011585144013477757418795084810619326785505513040742855321557308789789528,200727545010123037155373195676716569433,1644360053834124851059899494347431228150618,23447356888771741744569669006988125,41945152189828673927506035142103902,312791456391284436175968292925433035491251412124885025520383006630497753930729987383751439239365050701451218960814943,2236791837356968398221716454129463427180595300786155639316607258323370642059108170009855431521,24502874186638529578146048844829538,1644360053834124834132871930343378427253605,110356576607101797108096338200095887757124739273576,38944454997077333451023074685096812,380176407275923842260080016913644009504578146004177773,180786690877146625427060612515202601838,4660951431707800918099757641467925951383857604916169531726033519883593930931289278356020473024851800951821170,180786690887057403723516010550748517235,2220495549546292509534219199675733234299109880061495565547874736375929919073592885930422997877,25962752096817538833002882751959928,42837340469862738669863241236419453,43486615319706200879726026239841151,2232717765404299426051829873806189503265418690423491183051691579072056206872172906167523382147,2249014053214975314741977439313464528553830437572818673056780702666891257270279599816990561156,45110475893359959425771834543510406,45434994447018386152554990564086663,138791064456,138792375177,138791195530,138791850891,138791981964,138792113037,138793685902,41944676733798531495709248820712335,41944914447302065171209562179834768,139867362193,139865789331,145238496149,145239020438,145236661143,145238627224,145238758297,145238889370,145239282587,2204199261735616620841421323114913376603771806487500659306429011133700541262894782710921073564,2204199261735616620844071634168458209010698132912168075542785612781094868675486192280955818909,146312958879,140938351521,140939400098,140939924387,42593713841115384949275560861864868,142011306917,142013207462,142014452647,42918232394773811676058716882441128,143086883753,143085048746,143085573036,143086752685,143086949294,143087014831,143087276976,143087408049,143087539122,43242988661935772078342186262139827,144159904692,144158790581,144159314871,144159577016,144160101305,144160363450,147384472507,147385390012,147386504125,147386438590,147386045375,147385914304,147384341441,147386373058,147387093955,148457952196,148459787205,148459656134,2253088125167644286911864019636738452469007047935483129321696381918205692457214863659322610631,44867086978116139380684467528078280,149531956169,149534315466,150607008715,150605697996,150606615501,150605435854,2285680700788996064292159150651288503045830542234138109331874629107875793253428250958256968656,42269848960903835281478738002482129,42594367514562262008261894023058386,43243404621879115461828206064210899,43567923175537542188611362084787156,127616597381139409817474135336864093141,43162037289307330768059620097659862,8762595218031459531729805416698839,8762595218031459531729811590747096,8762664557181212124314915003831257,42269611266746657269405941041075162,127614650230198544068040666104337929179,43163225779453746131677400647472092,42270799756893072633023721590887389,45515668438861625791706024665813982,44785739406633699313910045381366751,44217831937731452542039522345358304,25963197756440607443559670334100449,1646051404219967433205854907450140184312035895163944455897139246713586702611567953786273305570,3288099321908733349558587888611,15553690544418354981137907793826672120071962627324697119426433687115519841034052018069357943100388,15553690544418354981137907793826668829062847984912612809488068572414509875562320750909631245882341,36672854840490146402280107889759206,2931578632419250345192301827047,220665883797424726302504623100560577512,37159692081219339868212979138925545,32291636424574613711617968346076138,3169281252668908119266956415979,3169281252668872081673844429804,3406956073380423186836915753965,2614616409171798506208734876654,2852329916837526664636671988719,4437086614293784211702045217776,4437010451524426632295009489905,4437086614293820249297304687602,3763492480381300689683561190387,3644650234838872628229737812980,216680227991626147812073671582868935669,4753961791930654664802058638326,4753999269073784576075503768567,4516285765982939033117443494904,4516285765982939033116906623993,3307908780684068547398021354490,3307908780684086572792720856059,4991683760158784831759117456380,4991683760158820860556136420349,2931567749578026538715247285246,2931509719957967308410813944831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1072435819130067404780405347099852834374179060608824168443057189875061934845003645835017664521600866068498074506968200008363754735846264442558530826409365255022333719265878160746467193479222003533154989231802935194483158420656898361389194439939514361120447506389856382260972689761020967156238845638300751274319642008981273519517430887698002910186510134398153327861466317266594187642165025474541108224398493829797532857965990999815558919654602731363902499733542694827905508877768623842401480502366765218478341012990918732388798603638367548658887649272972292541713233797327758190948168938717363377921270703451752243788629487680397279508961376223173554425595053830362859184627212817508884585118040924938875818545298198217299137047411223415566689084294670404399983512466187376051747097837335986796103141072165313796110635162728580793671652165352556958038271888333464589745467987417590557029702807440310575056401270108758545073921591597168607801361702881926332727749056192279143908013781266294360801615362304469322705994448592483574931652373055161043937257185306599995247797878464982760025548982974364113971842003896846704405221304928564270230756843611364002134520549023508809806150057624367776739096109848293617865649584769333627142114357195752613402886535138253481805453599384313467105290203496429623678885439498895917809012914169656143264636004172739168068257289339081104669123953970007870527268533013208328667388681817762325022759813271695307245840317813252924270347457083905256192143100441673242524472208378982585758561417846909390804330488694614726881493744810745132798898128423470062618556391978204588365102903862451026847240545203989116703587952353592584403509110044881368700565551217953325574217884630260852080910160487933422059321889344495242506216583530513675213456821980414780922912538337249628368944494266463460578483741788045308295924894714926367806824735589123278218505800409159420696654995188750460000427390660123287861404186231602816466500517181563106209871316695548162160603766084659445345103228750778033264139498779655089822772751717539518184592611533814973405183340692923731688319360551227030351413831905914213349179819611535043078240345664168026149177913760670784137887874377395435721620632362475429850122547555994790741854286792461495846133273120562131040752018756224853159509471138599381393998485235711245890042067884101297663711851281340684676066338370591550751222965954468980331746229031683021561461445678370609032795982498012301886982605823891918234209974609353388548940733972534523285438466706897872996766805203215898808714267682858907147533396702163007338214814378669893706378380390660439132331165665036120966563738082498351643825205810806910096617269422868227091271879236502975659921686908469383434505005240793584927716280611106565773495644705462146186323645517487196865891000968940382484690734127618221734984525917417039717534375606490600178293356375061448571072359715061320715857900536422802154379167259202879894313771762360767386583998683772295531648312256625442356723370014814913657345751006454947294342428572136386326398844317322598569140263282984850321522116034312178663117981293971127324027431710390810492152550910409899715141604502783094213261696116635858887869616262986238724548104642756167517451966121335116906349841107289163696604993707884539243488323162021781182507330607057758896289693393008991738199940058687730380268465419271529885316153883613510880053097865803250672434205516394327298992743699403623230002887842092631707057860325373059519507014600216428716881911834980146390873492091683920020712302076219789310891726346801043544641544870751150485177367651554939949738370734235322348)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3248480404358026903089242706944,3248480404358026903088705836033,41216362200272439403626001102967810,5031297842006212819711761978371,4991675297235325671585865274372,4991683760158820886948710454277,4991683760158820886944415486982,4991683760158820886948711502855,4516285765982812925730270483464,4516285765982939033117445461001,4575694797429831507103957062666,4575714142308998702820923479051,4516266421989107470946063881228,3288099321908733349558586053646,3288099321908679299764377228303,4753999269073820613670764811280,4753999269073820613670763238417,4753999269073820613668615754771,3446574990340905884941785371668,4714380351523042100809141457941,4734189810298395324043813131286,4833208089955706870690890388503,4595523598870706597417238139928,3406956073380423191238183490585,3090043418600422826864724939802,3169281252668908119269104423965,3644650234838908665829293298718,3644650234838908665829292250143,3307908780684086572791647114272,3307908780684086572792722691105,2931567749578026538715785073699,2931567748397308810611199841317,3248461060364195340917863093287,3248480403177309174984658392104,4496476307207549781085215986730,4476666848432160529054062220331,3644649025913053013600563106860,36348613611995264012428742509990957,24015492156778941549673108507726894,26936159182022499016046890506032175,29856974740725743986881171750917169,41216391921713714539212265485669426,26936278024265237448948147340842035,40891843652658051479112226904380468,40891873368057206489992163032306741,40891873368057206489992155247580214,244597423605431251003163463579737822264,220665883797433188783241912310643987514,3211666669366701461346791100682493295813825596,354244615838900883189965544579389297726,29856964820279730287409215859889216,38944771949623418457329287430149185,2874789851868243486443135362184751184417864,1481023850745019859579198114395175669470281,36347989610424589072672802137445451,29856974740725743986881163159966798,91714892801540740355956259979051239932860737852500,4516285767311230720409044390998,30830530399283615249872336041448536,37484250257423127868046414793086041,265863855375867962913309200399693517914,38944762012251852933385782236812379,212690516020761455292052988652118086749,2874757946501646635585979363391870945530974,4282233127266247505560042566729314347337978975,25962752094399687247816819930993760,18323798731628285118238634786950904995331893436524954053587252354608515389387991097033438398813281,868893098436704487309668820865621686774271911361405482066250110051,18724296300863455758687701356857696016819900534466826447952322656075181587971861200162743790113893,38944762046103104012139907586724966,25962752094399687139712835882325096,29856974723800044570451414247576685,568963797815905898426316727067970109098746222422339586718170994120558961072857955711781714702038191084656,372204367015233805325378681560091399282,26936109645077081523396694264648822,26611383109028836191610010159289465,66696020751470984733766391730077383561898155393595328294098046,29856974723800044084053858399327360,40891873368057206489985562741314689,3288206923538307164594506208386,4516285765982939033116904494211,26286993318060046824709804441834628,41216362206317068501699146976498821,32453915510862602248068972507731078,4516285765982921018718397142152,40891873368057206489992157663499401,60668581112232381681842144953609831217031139583101666813416587,3288099320875715681430851163276,43486476661956663344217073532376205,41216391921715633288841700593538191,30830530399282434370021244626441361,101248867491562818833801255342198914292288746921722165474497682,372204042546194121397460360335843202196,41964343434077515671583358318487119015909215471751606002810431728223851669,4991680133381362016668612301976,3114405128404368115794575498863585692045426701708126655642,4753999269073712500858944394397,180786690887019922300633359198328099999,29856974740725743986881163159966882,40891873368057206490011954241606823,353595011675925481313622101479824364712,29856826164950110498593756398720173,29856826164950110480508988338771119,36348613616830967308897256181634225,36348613616830967416983647238526131,150108559209498911688655360336968943140801522290255761590524080564266924391526845044845615254796014772,41216391921713714629284258033079477,2931567750906282192812317611192,3248480404210543035688134415545,180786690857339584945564070951157765306,36348613611995263976402144514282684,22068687851214777970012093631698109,40891873363221060363568482614940862,3248480403915305045320213468352,3308016377443467720003590493377,348928272010818129802198241841128772803,200727545010089187232423986059018802372,40891873363220765053538114991789254,2814900155290158374912647394560452309619911,40891873363220617479517355325953225,253903155380974455616898176337311634634,30830520495764334128664042811561163,3248480404358008888690196354254,4437086614293658086717048526034,196739779833637423912041247776539153619,397739251164516792961963222,446096283949101959950210265,271182714529760371142984030935738750171,11683460271360928952060639893886174,24015403025094932410672598896252128,2204272368433508911225842639361899491676179911128270856252605916305660568822388528234422899937,2236791837356968398221716454129463427180595303343961937829864963840028462128753235841242141923,354245183993966258135752028319805183206,196739779833637423912077283177338770663,29856974723800044570495402229896424,41297402677987046171928926058321130,40891873363220765035455546491966699,26449272401930184010181749831210220,2253088125167644286911864019636738452469007050493289427834954087434863512526859929490709320942,289791500574969112473386972039515608305,289791500574969112473386983034631886066,446104400660633770826765555,2814900155290158316873581431276759979201780,343615741612568149783125404800753407221,66088858179353675268031404005543874539000007140844163016267006,25962128096455789640779783964759299,24015403000916416018380015402784005,121319087369427989526499044688662689905019254314247,2285680700788996064292932294538292970803210514460970309503519703723395947168965747242324759817,36348583901434321181318742463747339,7405832655303098032862185503273322958962461807224272721164,25962752096817538851017280993006862,200727545634048443732645679314963469584,244588255926579839505174628633081713937,3644650234838908665820970751251,40891873363221060201438898713957652,25962752096817538850997489246410006,24015403000916416018380011912566039,3169205089899388377286107469083,22068687852419423748623281525495070,27098557110553816461373319265326368,25962752021863695313034909334672673,24016086405474498940258565040117027,568963797815893669744163739932400286727576699819908657112642536206143554131740919981079940096485051634981,29856974723800339790473566635857190,271180037271499730046202059479529035047,30830530399283615249872344632399144,24014927634359181999515119844037930,29856964820279730287382827581805868,25962752021862366931282223063635247,3644650234838872628229469377841,289791500624483086086589599843102627123,353584951580955029456525739244800513333,180786690570086717552731123186665788726,29856974723800339790473561267017015,25963197680277837977869680838186297,1898643865285443723283436009988607034797710935658277930845711495656068100044138469324991272251,26936278024265237394896148203345215,29856974740725743986867969826723136,25962742176372263093350481607529793,27098557110553226165562959485932866,4991680133381109777697224824133,29856974740725743986942745207379270,36348613611995264102518327780742471,24015403004542750683297541253535049,252563623901301424001009853841909650763,354245183993957794326849152608494523725,180789044280397931634582743388680099151,24502874167286566609022247913330001,29856964829951874786153388748281170,25962742176372263093370273354126675,212690516010915964745421141548668556629,40891873368057206742160748763059543,180786690887050145888953636101090940249,29856826167368552865974546345760090,36997412994933269685059215350306139,4437082995780556760633517315421,2232717765404299426051829968179168883791581873640941494539476453811250929511484846752056776031,29856826167368552865981135898318176,351586159847331051444157930458828608865,568963797815975158644947781651943222997977668973104071404310723245651563421087803660293038969742238717284,4660955911744899096726898743591204811832082431582393843427565307934570391805758052604294835171795701152912741,354245183993957793293813470082250151271,359053624936848659371365739,2703702151933648721566110946669,162184233775764140360870569237741704559,25962752021862366931282220647486833,29856964820279730161315023364265331,4516285765982921018702288819572,2931567749135250637747737105782,204715715834672573900997489475398571383,101248867491562818833763137732981164286311910151175396384445817,1951606800670140346146784368805695317040316052097591980463904197061151587504832440714214544762,22068687851210498055109441380160892,38944762012252443247195142530569598,36348613544294975410161736666748289,289791500822568000662839593871653606786,69453588600572957368191445491730063429234290196242474492103757972644824350567073621007781031186830723,40891873363218994328232227413595526,4991683760158820860555331114376,24014927624687332720740317417149834,38944732301690467236285229141333387,4753990806593047240681904969101,40891804034950016888066559675471246,40891873368057206489992154441356687,116933333969600480352173641170382078465030152787344,36997413005813749779671864846849426,289792230989302851790598324310127547795,27748455833809861944499745350948245,4991680133381109799686920508824,271180036964461581656322212317681587609,271180767418438420582623331999615292826,29856945013239101721331419107988891,829421885018197189747188922314487992687526069657001245247674258848,14274088619335996136739944808491782799710492067,271180036964489387983389212711083316644,24015492156780269859370401106793893,265862394982954168886372903193915430310,30994037522090575153807239197201832,271182714549567412066698020513477563818,265862475835275876673440246468148991404,271180036974392908297564157524103140781,26611551471292030678585444024489390,24015403025097441221909818387502512,3169280052597579674625787073974,354244615838900884223001227105633670583,84329412656446674258874733728860117597837644864191280504591863286641828666659851247972068089638666400440986899900,4753995645838190659735691204029,3248491284542811467755845096895,29856964820279730287382827581806017,25962762000337853134059480454010306,4753999269073820598275452966340,18423923123937077778368996593681986951071235100748010216420000247790085501567414869708669959050695,42269383506330724808859309045880264,44785739436860976929011275919660490,18056800352138171357951921833440042439881008447717889949694097323227172810529231157466376078398923,13535889676518532125901753358606621379370477517891582596561,42269383506330724898931301593290194,6969593825451598071273005129728970432821091013605510627438522326422997,136649414102,151203619700403388973918031020139928584382518483577833924662328767739380637478277489549201630111995360,18457297921373341998388323643586502002494562469172244851708942455097404122249281131409873529247202,18457473107959398068105228395932295036021804731443371259968347789500490437886801899460798591571434,37484250253795317373506791852447211,2253088125167644286911864019636738452469007047935483123874519730574025534523425285702271800812,197406017147406284754602279276915365361,877082856487359434441598769776759595466680840110828247134230451706,1617154740712461376995146671016831656171007]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1087413543192951102870153184795524417708825524890299127792212970092701950794194318821633668438737992563073370358150785370796768471159937148640176520327194916967556683239515726794488870690539175025376142344211574592056735366197277618590932577358751714037871082896549996966944234713493325344927201751194433490383455833756365392703849819295378648679991734609640171758419827432467128120594357292926240877162869052473329346520829076783155821575850442055477460001512386435236948632050164066157650762314740523549186381245590640818212614223183494377074534173568619785257115727785033285151753323468428015368819071993717858827396128396585765697828028281456791119267131574810140739395146024214311587243180345749246892792907752644438540462213996054349933513108163664935691179817043071671425589234048181695909820791781632289273167461074264342162640408446135833537726971923024440639336518917377382264744863307316023638387656006719271263214855898375789668224371028710467124848898442015628676668250517813551281941167211754079002637190110901846660179813152084341804870772205225362549503723322569865984534581832118565366440150690286523783581540962007209848286689177746509268065351389155541777034790942838728100201551348474706577994443641897480720336446989364405849848040381203660455823211388835899891721021882950334871542070169002533257259266080011391980389591466971695569318511239780442257335844201464317852298698225815752927657060827165985055991653023831748974734699065001843659358665643634092449939231126014166900389889092439165192494522724403811008386186831870055784385711349424606962565845436978233303901790256590196270887759647054359670051258915352203616262847221487297126232898537473031552115236654494232457662697333335702197747447114638536289570353697063532483820418396482922950000745719070476389747850630349205377415936323268961223470332675448904637948727034388513476174468307446065373542684274468672895449738499208314950325967175389579267627159061470865971241606545777322949680058309414058066282784467536905498776243605206113447011619297034074543823619452080870938017796641003044707058768846788273707329806786888439915528340473765017788958989987082704607626497173477307274095704006602076390246359125023824046948582596537580341285408186300984395186409442570283537874950924606631230428003853433404030524803361083526147886145227836626977619692074938686834790031495855331447171585997089745647815159076679085178454042718203004611446584168629396004990588133851442686190941256098785490196839199552931025547582309269330628324661865199461404046829911759058475191600211437940896138214484489874778404933449411125636482120685085103154040261082686652748055951217490529256154573279876835666868940558714272490640580228623700382506901234517734628398199689894366307002291118604796381299355139214933373061010774074993497056846533047035248008747106490777349938352003202541062257799149920493663438587712078133396890544734686154899487690983231507223080728937821880536634361858969515600357696036075284820741818269294076161624768543633313129204412536977081589134383490557427457450922374360953302055821924786494992107732495807954741397604326398042691112924123932116974660451728068463589306799841348674824044187557185968281426512543521190843633241489488134350371474480551844270650503295451456672367744751719032855459749723636200933882773357823028722581935081931330978888754114817680237777877674552900571726659211176105790621465700671145335360840266030701707055016791383937928089099783371989841885761145684664378062173282476305873144634594738251101037823547165637139844106366463693687703822779377560112744736058628015298764522864106376168898336749792963513296474212781811462988764348275582775277620695317885147833704692098347416399472040256207176975255486108147698874748121788615934679550787238652579750183408007950531085697855279404341743556405543162276960115309737032016510539255319473283481647265305423360927427424984448145305339111263651015366105726439645127534606368464709595905499783860020367871047161574650770288364497532885546842234138062297488501313101185523650697190734957042)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28234342320872701009454100571133448,275037782012811274351257497410387519243509005887530079548154376827440426588008481717261912,36348613616830967290882857672152666,271180037271470711399096520520044910206,33573947999610751263581233860998092473360779517949157787497720291713792152023799731932,200727545178482882498184913062997464797,29856974740725743986883362989512415,36997581374121425610610668426499808,271182714648602611815201425556213864206,3049098175319061122623029178705868187834127,36997581370494795833821169830860561,1238660052585704562474336502700864829592025887648446685035814050688647204672491326182714149602341377546002,22068687892318255800852101250422547,9913349778684469736313746971331000728257513149076387614826762406389437277447783230571427756349263,271182714549567408672370972777689913170,54455112777958980425555,1426203646406363384273394833237,203386325559850936588295129537867519830,36835133924361464179372770690438999,29856964820279730287409215054583642,29856964834787578064609705617561437,29856964834787578064596512015816542,3169281252668745956693143197535,29856945013239396941346969056876384,29856826167368552865974538828552033,29856974723800044120025480812861283,5268813058533514346204580943716,5199430377267353556949168985957,5556111869978225804651614345062,5159874335076400882013458012007,5397684562711358952885683885928,5159816296010221388152397010793,5318272621038750063339484911466,5278658539781617894542712936299,22068687852418981315028874801878892,4991680133381109799695511459693,25962752021863695313028312264906606,29856964829951874786153388479780719,29856974740725743986867969558222704,2931508511032147689380639905649,24015403025097441167866622859057011,29856964820279730161315023095764853,265863855375866753692341680591165986679,15577564092362419610404890259658616,180786690887050145741343654714395563897,29856964820279730287382827313305467,1742442458415038590910637794005344580048764,29856826167368552865981136436107136,10293790752361256837777119048910054920884603893012612804662259174526185609351662284213435528336728666675877762,7405832655301804404521746210157450099587636540951109179268,48552154674371923908485,43829788191502278694790,330041766593454182076880775,26773830569670458164952863059580809,8762595218031459423623622881810314,8762981469831269181649889574098827,29856964820279729801011659206334348,91714892801540740355956259979051239862490114398093,984800728847886252752229897879882612347094704056276878,110355506171332270396682402819027104447519955097487,1666118846724368421419410788357719806023568,4753999269073820613670762747794,26611640600556564756721445286188948,135575672725,2221506863867554576318773573476815794345878,43242939167307185580800907216590744,38944762041267400859782167568881562,3169280043742926342063968491420,2373971973440353332822661843203198518171550,24989711405600417246976269611571106,29856964820279729837049257687160740,388070205934956382462777255,26936159182022499160181877307217832,26611551472500956498200064340236203,271180036964489387983281088936362645420,231768049961602015345926465117324527679006425714088904326629023309518920435676987218237357,297767842154864438412470994213272983470,2901971893439123215611988925883110001842095,29856974740725743986936148138629040,18056800352138171357932923479065228269762951604678203804617482429197269115359219327082113711511473,25962752021863399894898354881599410,271180036964461581656322210144965105588,99063207861,180786690887057399443330880924664698806,666201497062666986223640130661319111583151661148684484733104784234258060679806216344261016095211580009415274106984377,40891873368057206489985558176896954,37159692092101738279995128829876155,4714380351523042100796253968316,4595523598870706588606110537661,36672854840491326939714692990801854,36672854840489556052283616873846719,69453588600574450613006893116523263001500114325285943809029414590024992921230350710210041995001632704,8478221264719592908694561269349160278590158787583577172904791900675219889815514124368851133306817,36673023200336669751432079271696322,38944732330706458010655569989900227,2177945402042579981707936028535229224818629,9048371541767018642498961886928035963296181382348410034124,1481004571746467187767210688394810408146893,13202983128245516506623520665225158532456880079,4437010450491282843585693620176,4516285767311230720409042425809,1644360053834124851057833404948181504202706,1595471651057511637145781069908116348316134054427727828,24015403004543193477223899436586967,265862475865002155865607708504244787160,343610791872621557239770770623390914521,9927175895313426646942497335967335287265898593392504574317924599003548016728860799277798184055754585317054429,37484250257423127850018807111456734,546373801996050306939014270163092678017295720078543058361047422943,116933333969616434252208668891460359412122296522720,343610791872621556206735088097146542050,29856974723800044570458016686970851,244588336937369965121498335066463705060,1595404420867097256681728889255074673556724579534215144,271180036954583449817358817478283368426,89397958635,43243523518530599723453031593023469,99063601134,960866084763298995719095220484887620528316991672522738,33103358707245695955364507380619251,25962742190879372856670636689332212,4991683760158784831759117424630,25962742118342052648240021454493688,116933333969617100732574493059120497116948065425401,3169280052597579674625787303931,1041739373099355179333773507664016218214481359213565948,1595543633090957914511110353832478922318891348195022847]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 38564466783179216722019969320623692385985063264270224268499398748040354599980191697502197081201821860574005144252152334895552211323895802156237556071058659188292010574986185308047137393132239307617319289381722113616547189888757485005679381393466624933388199253714035828392633321721533121041609565248589538350146068905116528540441353470161862307863349592828246537764754980599380238082815398937050912872385530205576771755980711132588882756824120152972688585555324482428969880302414918176361144471548191580334124651413123540329800803736671324444018356320565535944834478009627300087022151779230191110415267089716414401564945788987803586610362801158098362597476497822390378426881624924057328850029461901866169285655205520814086285728854498605612969547014320638726353250710884359546615373801674541034664296622988342681123422428473489819712512375365857593997912377790428063396388824516521845968236379190182136934806851446177084898867407995864098347744168133589840734131370706355229282664840543480215042605605086619729114231061806614355741888742075192841021481004056760043237188226562356874051861201024114858316500327621285806229150120181029664724265914843704486701761340003151249268365493135016414758518568151269985124652742353827194479550513181986533785799717153843084169943784602719121455641843419584992913211647439633408704528301147659007578211309786118558477886911169186984665969105429758855936161808712443840640083995895455019315891372134837393176797527996709799866649384750571561817099927697424540250675088805842148171244054734422316335962374171928796655181313541016361879879380166001117519589005073790550050808623633025963027502351111605459133884274934093676945914846084988248334904433517067146929986583857109505153979810983979582330674057536504505343466806112510619169856915919808291511614056962451423626264162322353534929177222175056429038057937773937351028280238188525662986536239531142146762181375336529145630922727151081887430269359637512381565278089732565780613473541717417224497898493583340863759520147044395318578579764551393845184691856231633298016439784335243156345628709539663285024308184086636469996378560254908128131825608296011555036632153195998957238427832287960709295679017362533519966335078177112508230881643511101875914411323985152457562268203481656251836373774411157303362668336233383872016112079510424017151269854294926623570846400638411694173913449380113702753877107426907264509883589632298136307035158008872749911832753827123992496354054523053998780113447626395808552195417414598338651601647422125383329866002535362738501698316029384932514189423758993071229427734023354680732492535987486536791777866160785023377241243063432885055460591128606648079879126988346166238978016265704941215631121244521207264159782843914976930395841064242760061497766457796410133137097943150992336434951160886409089518513191382579995903162796273758998076203759922506157205236985930258295740664270951725335027064665978409299627538266924444487833079455266341253146072501816892590807586943520148522365569210161492514514723212941009885615811808373114169033813212328082346264150610913250993470346674423445248807489787798914542495316187007969852712581023257824848257388087327004527328708477155018887017377158260746577155635760566239978991102427344552649476983775595944908726752457727795764257305859254416236139298849783450740299608139008426167875246977923974999849545023548151991210376184930157135248471964656993833729957582722)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34753566459996380427636555832741417969961038425321494710163460,36348613582981044431769426878961669,2836665593832969147565469073300193905350662,26611551472500808888218682208196616,568964344695422247050419995650325543703272811111781602503952118055076944527087894575338639293976069576713,2373964665282911193225364101751031268513806,38944762012252443301271327436412943,40891873363220765215667701577127959,1676351158447707021379429871965142916111817388424501273,446097317110909466358945819,119640824322797747452775220116616288284,9913349777689701683651335147588821794887609527150801810440478926655435960826479117529456002045981,289791906470760073696248072816679327774,2297891170954439507351533885483,40891804018024022215649638399842348,44715231907040337172525,2236791837356968398222489598016467894937975273012987839488252332938890795974645666293923223599,251163656181583694169036077222043820973509815499050369553552200277503267172213630130493489,89936664631,225985959905795665316196373801070106684,2221527468443259419003644089892929213831229,36997254528935653899748888864331841,3654494503766829551582275803202,297767842154855974751142071091638736968,36348544258338844324355649970378825,4753999269073784573876480514122,103857689066296004630471642159455290829407697806589199626082379,38944762041267400769710189517477964,30912432514701915903784797619132494,271180037053621070811828468729099589712,4991680133381109779898933352529,244588255926579839505733129961919256659,289791500822561956476607513468725762132,135574886486,343615741612568160409747186292697929815,27748455873707955892749851991152728,27098418441924980053435779555825754,3179183572912907672899575453791,517868495836902060307058383730722469274446092082190434,29938094473203659080596152629401702,47371563053654512605298,2941594590952405942802891413621,23366871025121762678820335533168759,253903155390880393044392170315171993730,36348544258338844324349047531411587,904041075565377921905630841241999991822377204750489736,33103031854804450847416890883315849,2248360270018290800717692246156,42593733671128260689424696788293776,33103031852386599208192030580414610,3308016377886189575565006641306,1154374713683981927244197666365726601549982,36348613544294532688310568200706207,388071239078751689385285798,4035078225666535755437472751280808515814889853677817837244040194557486702847343651769533891244164469665900903393024022700,3327631278971368703363282246320883913792297373242009887622066418614593751839185072,40891804034948983438035273108461745,82523053139773112797060319172493198057334702525152011885981628563628344383940417608343649857396638663198584903860,373574903601266207319234751,2416733410593332912086616512705,446099678294150901181552834,2009142084206316353665429595411869469874371,29856964834787578064611905178605764,11195665625187754118371030811754408379378931909,4516306319640423952865722374342,3248491284247627533779473307847,29856974723800044444341828588968137,4991675295168948019971099367626,4753999269073694484289868011723,168167545084268393155125295984755382477,117294962603305992483205987340398834979784388548814,1256566253950348735080214727650153188584546373658766211506623345160197474509783529465935036595630833670351,107069505615490646057029528997785546528875578533956164713027793,957920064176400335405481564922562188691585974896367826,3564773477729392271590755623618676749075794301837241762774875550662799841341774035,5278679097571677947133996210389,14674674404379469239460428492884139133164951766,2009142084206554078047524597867788462299351,134831242885694185532614019599237824513960719784152,11419359161535729140109969975728502133705283802,980554908393378670689491458269,346273305009732616400683410460113279199,194748884720298308927348689736665649560902680287456,26043871814793216247707131812813026,26936109643867417779956117622102244,127165450817792380289737563323824755649106491611365,8762912169371864912962428359252199,142237781261931442907707041837365106920,27098557114180593920217206789445865,26937228869813939141776928106125547,4516285765982939033083349997804,8032388858218151860399957738625262,227315350190570389196951915093632981232,36541956938209240966662420811063165305217582471409,1069699889406013868998261840116,1486409877147907927196495103754901710280950,22068044119972070678404813124016376,9927175895313426646942498246593378518076400586890273397842412087631753822419261386064865249167138275258538235,15253317367491976874809360469789684988487826396579923071268651721898578373359788892005446374398208,568963797815893670241912038915692871076762765295433160643872182124555085695034067112549415143625313753346,2208725634660141052526170478856,69453588600572958400412179182647631597653826299780512706027393047336870294840690772597577542110845193,4753995642296361760984998615306,1365027924599411942807367701611808677928285513337018637,666201497062666986223706916923336233790245385912777331607401910779943700091568353645690102485027828167851418130848014,904041075565377933207963028057686032226135089380333839,271180037271510610378578591142101391632,25962752094399687247816819125557521,24015393153007870083274670648596755,4040897443360881755720910543125,177735384003760520365056612203318711447033788479850412985051879706,26611551471291883068604057329113371,3288099321908715335158465960221,33103031854804450847416860818053406,353584058986549653701798473273676437793,106066052055261778236043557234572999429020523770869550491703586,25962742190879372658496854553041188,1742442458415266419026415990804232861686053,546329209269126762632302446688593689638892361587204096438724303145,58862568382540988876558534470532245223172496224691179100511668455151343915,750430433181945815379398576720712732711729806218020373497479960877,82525731952876370339855612133627710696069016825552560027022400778218546746177210651623097629174607201462945061170,3307908780684068553995091122484,3248459852176353591022632311094,38944732330706457938608985564256570,30830530399282434243902862874024252,4753999269073784576075235334466,24015403004543045903271312713062723,271180037271499730046202059479532706116,204715715834702797046487874998929103174,180786690560200124561358153000472156489,5538277075636878436290172956121216753421283461097139420146602099687590395314259691415674158197776929711429158603848980814,4575714142751846661379248822607,22068687851214777970012095779477841,3248480404210452950499029424467,3050580465614672569824460446038,271182714648623167095909736406833699160,271180767448148981820602349378037619033,244588337076025294740530558983204149596,29856974740725743986936147869997405,1101580558531926037826462344994855955352615709913127265,33103358709663842742498945082857826,3308016377443467717804030368099,180786691213871154472293705198686738788,29856964820279729855037263354239333,14274088619337862504664399796668290998189955453,6471137617292096751133777456745589411463418167251852678410321908865411,29856826164950110480574959842728324,957920064176400335405481594633123131540712572475349381,116933601584033243986783655093547179947382937164166,175401428183101427229613827673078337083423846734217,29856964820279729837040461594139020,112543654968936352920353586962009383450412436822414,2896559281503001531221625884028547244300687,13070103765463135331502226614322835946057890073998031690129,82376893501204925840215056472526309107813684706192700983249549688716423741702207579296980499405003754543254903186,18590797111118398878548868008588097402978191281665561642812873965954695296575744616149981573978599,2285680700788996064292159150651288503045830544791944407845132334624533613323073316789643680233,36348613611995264102502930590767594,289791501060241607873256039778228804076,3397366351726332396163460740420206638199868014618568529225006085085680,29856974740725743986936147870128626,29856826167368552865981135899105779,121319354978374359577964099074269142554329829448181,125340695229855927003912791701414999604654445357579791613614867263384047764911665953675773,15343566102543722021379402786885776079157631487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 27033162848871319744451211461051972470046140824414581252857023377218346645487718392576483768859725148430147605896398392399353906797162941377424224321279432662377740730092270875049434499857648875643790207479027913314200216492999200803573767757599432515273260462984524352646529128529198514181030589851908711655104981245053714578386011963895888217746282961900452938927079720260868962090149885740906970686814250222069758161429088178615881545546783280757016117437363029608966141728810452543959765155418729694768482133018398592029638671952120887679867456637176284587456811864728446078575616344750520038873107236795966473975080172119596311640814674660432806421010529257678684912634347029796626083888502246309654470541429257279580601616950614896193801410375989275023711052107867928749278341912630221850205307179751215125665585793365128561735836615677304834799869455205674313632843488767411642723444792013619558938887545148382237624730030830388193798987373549895375789126772865698442796472382835679385937784628570717696228971168850547960228314428067208466853682194623139097386814560084596934005723606332640793452542741974304541424932008015889570824009349383660454467502284423970583616164910640650252226741707935870795771795100465974380603310911245872898543666915463395950106563786765028597052859030327219577900438173175992400182546204335744193696825500025954736248415859531365628847273651987552918312308116590155524305113942967724002961063685130607332492768968325691600691910040316044557570853753163852894130196155385808863066850971896852276128881208709432752849525008631746453366632110962243775557548524832862606809097537445423112564006330050373055528283616936790472998309524183015930965228530051815003484987128086531561343691066903216419245501657316885327268580133303363071710823300101832758212933388082467559566949774972733068318832208881140270544585857636733574127594303257395199386426866524759011664451475767320030541587729240440217229672787859189147733858671361995073669777582572572287174129470740105741771999484885359606233328377066691298380065438437388799796815608749200194175134644133069421450322197183964325729338373362771409890642076058568110693041338980565413554558024581288373492335005127419436375926056718814336048900328564506330205633701035213204094556248460354367149144950707931769261528504637702866411127188020914122318876400367540614749274742973516129302794165595893593305519255631273210051786792205459358678039349597277129052283251853768309606784444714583907597623875604476926321318350915829404939591591805109638467909030393871863816454761440160446064844741283645914216078457987265232660764575063427423121094020814433630582251056436936101180840097928028844227548344036597645182956347941203960025320818519965878060645842569495746373635084262864324354485919069460293699219743557617466433662955057922579619872166030771333186770591364170329381644459038060983310580623434665275879862855251446426227001942491928864553067353710936325013028655509828176177064034155551818350073667461946400433770282683660387504735743501323233301120242000141203267425039530152043452893260824414704796534399212094369839684109090698824791311609291803288653387769587379212524935250987447537361391628516830558488728521232673992242764736272593120460177860179444362329848010739717035069690053779087097393746834803899247989578618079909106590041109310520323778755071586419333307698624214634864949582703444802161188173764054642141597348202413980704583324853118412502649578904205651852905769488746701805955793870296171972959293498688010449693990379834682330611039811945027603213496819793155719173149927106797304513062014214402547539912)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1867721903769015140294064607982567906975258449337391780579472020858312989582924362,180786690857339584946068480707029899851,36348613544294089822331009730648653,33207904660844987030095,26936258217225494326579274665302609,24345952098994858811572815301625402663284480668779209409562680620205558778317747034707,25962742176372262967249692041452117,271182714648602610782129703237834250858,134831242885694185532614019599237824513959914478195,1211813463783377276238097767447143026358597116666087646071174070060071171501284216394363640008251349408438,1077398157742562061437709934055176771533785787681813121468123187997631745164149553862683278249621501090528,125703770752719159187607211191646153839816340675310,13248009306328864790355092545181346770279766776,29856826164950110480574959574227705,366887454814187672286943430155610659674,40891873368057206435948964282637173,9913349777689701683651334043174576955577687886413791533920723057727206466753573200363626485095287,81210161378834036192471728481686134420092218298246247872094120543640300934896886499455002806988151807]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 85866343650774814184399975339115726364686855347262459190414638583032331330951851390722510736615399589748644895181408447865401163012733502260987741852574073158474703159510347764764189325098953505029043735389110786240067818628680218973050969143736093060977482152729035025735910395204496676705486625829229655390338493847364264864645227686678640663202728745976191704377474604242191107783762891939828553088847916014466438480251872375710282786334533736324240708373079541406901204293729029645464310169596376648707804283883638450507427408708253816602684549257356647914330667140773012707094752533935463701375703211459657771029234093763289642327098991943344309344548593811342697646926300664709711179521509214124119667042714117620924362320261151853657211137973725882808092655591872828777993619211940635438056035834846876901805652035457842273731158110191503306791750000555208860575463522564613256183093621242661681609875314789087472040222504795048498508775458241632510035947711336212501069666419780835054167252467326232791849435191123901398822991057663979989516384323257583543577462123842188279371307497451103641552786649111228721209665416090539956275243447440827421973741770188131052744037184686039435169348094974271629791054313962462707407667909655282707559166951826614681424894870965770711950900678881830798647494173706929641554494700754107480113849850134483159463961497857752103510589784493003360402193993588512888259579717923942615608479671306470229876628213908253146921331733542303682039434924847814034005838697855852047559815869661460941121364749195925113143740756522312660909973043780635822532599776177538298267373963527196712658648505912832109480948346047385838794616967431181691231998542283045945566682856168373250483347633192034333358327900439050114470556664888334017673034933213141961412526293192299516484147783838645051123856631413387628601283120728340529285193124240462591810658095231080199268980324409882121162214593810378475222156458810959141487773166538872643366849161705053442326829990548754937647934839435230332876195159308183355202565566321243479998488812848629348683018263390268202492444465428989591298232384374922908727633151450286816200146291953985254158163306029191259242982497575429769194061594323089419960379096423126346326312790087020655271341180430126109972667052458428030051616775397773828027940544594530979721305816712685051236710005746065989296022932352622436185368299137531475577018824404210701947280385966955486336457261426381192322299588102292561102090064734092314107485674917992142935722795003635116522668677994405100163973886608371914857503021232951941578324805955892295581730330960595689003026353365422350634108043968262595777175778114038589529334216789522608453351145828077286159423471429201062044958207876930607873836194121956315103162517247732105054886844599978421263599004476314412537484423059548965841024089022445751502452690121)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3268310416200443119517873314839,690826548481611155528701818713287953286533180451174784549485364345298005068680983930356957179981132472246593338743838,55661830079793778920478522271067703057398231433455448367760632082877652005,568963797815901824352603284642714150873884735324514278269872213559688195039482199206924341016989194624040,4991675297235325671588281195562,4660951431707867745096526107793114323958863751778420967586793173480965694428214472690119386017483276089924651,4660951431707867745096526107793114323958863751778420967571819357519017073433730270881706044532308177192066092,4660951431707867745096526107793114323958863751778420967586793173480965694428214472690119681327537835921742893,568963797815901824352603284642714150873884735324514278269872213559688195039482199206924178867608715631662,4660951431707867745096526107793114323958863751778420967586793173480922137620472295779800889661424217312304175,69453588600573953168042393144862567245347257730043246858892133210260713588790970038737322811477564465,371894615992601448418451271687478812480484863621109835478083851737548206279995631184956480532413528662384641908513842,568963797815901824352603284642714150873884735324514278269872213559694177052260873692766902574798122097715,4660951431707867745096526107793114323958863751778420967586793173480949360874602267643873439184247126415744052,4660951431707867745096526107793114323958863751778420967571819357474415583036669024596215428146180091455577141,568963797815901824352603284642714150873884735324514278269872213559686201197488521831491473649737251527734,4660951431707867745096526107793114323958863751778420967586793173481058262530454932123966343593080125273513015,568963797815901824352603284642714150873884735324514278268044355258463741574147978418611577396691193666616,568963797815901824352603284642714150873884735324514278268044355165894974070594112792579950195482772479033,4660951431707867745096526107793114323958863751778420967586793173480965694428214472690118057815881171177937978,5871925420732398971548054095257985282590080257006124191046497301044082256963086571890574224858413856513432637,4660951431707867745096526107793114323958863751778420967583800018127712005251733326152716438393227926241909823,568963797815901824352603284642714150873884735324514278269872213559688195039482199206629030962429362805824,48102813046639812374921659148353415434977937465394169373052905890153121849041605196927590094964498393873139211329,4660951431707867745096526107793114323958863751778420967586793173480949360874602267643871815834724447109094466,1077386674576124399231297779346566560343756831427596469533753872824028189292232298318410841400556786916419,354246563187936337726579473214343552069,25962752094399687247810222055791686,244588255926579839505282778795813018695,121319354994709242418164930236384027518114983943241,15239654589691745274119685521347923148656443010573287004295283642455707247570183101514,29856974740725743986936139547647051,15239654589694837580002407699732371455286924162211553184760549046119289831665768176716,29856974723800044120091452316818511,15603919850086042331436335590843419929168598245012638806397841360248189990020271152208,4753990806593047253876044766291,38944732330706458010653372845956181,36348613582981044359694239849684055,221990000487332983556787324546388696153,29856964834787578064609714208513114,40891843652659822492663888360479846,244588337076037384737118945158031219815,1595382863628683746732840535666752228087485845148376177,38944762046103104120243892710251711,8478221264718500142583299944441231355803176335736169787386780670227635043125232331678623247473865,4991683760158784794366862728394,980516218044207988565208046795,69453588600573953168042393144862567245347257730043246858892133210260956977706213858782394781840547027,66263461243426828852437,607236782049738870579361030067394940360754485648823224289259003110,607236781166994497352980530350797462562675880073341880573775420657,7185011751109536614300512050017637552139443036587885620012787420994802,454392566466302389269160511896656087882379375050238118184423327000402292281742765077769726614198802983551622459792630,15603919850086042331436335590843419929168598245012638806397841360248189990020271152375,16955419813530644156493166779352113533187088178223832251408131182643192771410924541275992657861887,4446855936462437481309919485185,223313554942635642208105506842235667005966164760242440591842161534627219628564039376575757,14986318988001863114509984854662863662836569673760541424722883996095756985117723146060218650860819,36835302284205626273263096877391125,1829384642090071187303830705458950124975429809500795745898430390486966359247333842075851169061,250666150805128495305080184906714370476820135195472156227530414208639313296799189258312998,4660951431707867745096526107793114325394480918388621540829895876250634604649555805025912369948649246832041258,3308045404797508479761575779627,14986318988001863114509981652239062321024426844523800619942753194063933111451303869968217967172915,40888090232358596698845174755016572086881276292314420528833625807956707990387260717659097285899941335413811158324,80719372436202808243850765676563728071172852321799525536029280685142973056331019918803432298505618538835428351285,15239654607787792830696766814373494355180059250254370354173974272184213358171666881847,4991683760158766782167377419577,223313372802588421067016844069919792011791046932599554592863566015747646737910587262606656,1595389806252153703421801825166832420255186735115377985,23775039039284600272169430545164982309942828364,2971917980834333351022072180374194660867051980349162074892852720542284617585302861,8478221264718500142583299944441231355803176335736169787386780670552450704811529736988742991846734,1069691426925276478632840240463,60127351070441838501715812237602948687449858224553903475031555731962705809427185719503590027294081044072798199120,609280023460963319224792342707761706216354314868367024195695307969401895856667469705031645646977484561745,4991221952192211511089498871461983897324374547401662662211135962885356667069888108439697228928810399440149842,609280023460963319224792342707761706216354314868367024195695307969401893747277059047597821348454737222995,609280023460963319224792342707761706216354314868367024195695307969403225409181808279331186145407344418132,609280023460963319224792342707761706216354314868367024195695307969403225409181808279331276237193785482581,609280023460963319224792342707761706216354314868367024195695307969403225409181808279331186160803191561558,29856964820279730161308426025999703,5159836853800137316764074810712,826535263452210327648864243922900801194153928100128029080994250762889706712105974090123218851620739718489,29856964834787578064662482176482650,334955235183481624156939671593095758535731415386639732972205062618782448161891845411920232029078902447356532437917019,492563259969059541006055933850443537869141426332583052610297095400926009446775177304612757821632650369653318246047068,334955235183481624156939671593095758535731415386639732972205062618782448161891845411920232023032945111652485438741853,334955235183481624156939671593095758535731415386639732972205062618782448161891845411920232029078902447360931558169950,40888090232358596698845174755016572086881276292314420528833625807956841827545497708043706059109231443366293642591,40888090232358596698845174755016572086881276292314420528833625807956707990387925493955883072896559943102551399777,60127351070441838501715811740279727110811324675495386105387392750103327782049195916545658117949702781762042699106,492563259969059541006055929785323828429198735841329146912261957384088941938459312444119000541367098560427844595457379,40888090232358596698845174755016572086881276292314420528833625807956797215163406449335822325098891094706138226020,334955235183481624156939671593095758535731415386639732972205062618782082786482512686190681107870723376601618454781285,4660951431707867745096526107793114325394480918388621540829895876250601936210669232690241539075180675377241446,3307929335227123279076952317287,4753995645838190659735422770536,4991221952192211511089498871461983897324374547401662662211135962885340313577693667716712426793049360309525865,609280023460963319224792342707761706216354314868367024195695307969401895207630362388178102004274849488234,29856964820279729855037263085739371,40888090232358596698845174755016572086881276292314420528833625807956707990387925493955883072158528041771490975084,334955235183481624156939671593095758535731415386639732972205062618782448161891845411920232023033978201382606331813229,4660951431707867745096526107793114325394480918388621540829895876250607380730000321008997533349555403780889966,4753995642296253656997729049967,5659071313057130615134903126915170921677699811807931701661657359908146956578373693595012865436456752700393560124801785200,394058244478073342975358231743311179243339263826990913402082734515090523463337422335328772013387611179860601600056689,29856964820279730287382827313306994,371897321568705256162582286119860432699324099742152743949982316960471467289276520023406164470240821314349439157116275,371894615992601448418451271687478812480484863621109835478083851737546378421601833976303605093669417235411008082779508,45397291991284356496392977500912940976621687453748759213633276695033746252452955055283812369749788850359581646197,4460688102808745235149595802857950492928089462,5659071313057130615134903126915170921677699811807931701661657761642658021325942579085535950727107383251142005823010610551,371662855671451456625337218039199448977390015729191832604469819728364899947605965841818015208286396660194863419181888684158983544,80118145535012706937511058643785657792164677589278995649128214196430816770673173590968203189596083996349595491706,11419359161535729169855591981099876800440966523,204452714701770815012043952357595557699584769241240072691434996623812379779086035110659468164001566014222955352240906550819003773,18172376793522612617061674124788489053220442402526350253126446553505821175215810217682489599218658800258627434731326126667368375064305022,101247788698510399139061147743386623089735461782523130443210113,66690577303360200516638482261790904947753847081882024176360834,69453588600573953168235096513965234059776004958973517101640621896854699265794501916795446528030383492,1861977217711422958350751862189374370121288289924711459388680118016112462134366494518930054533,453163959348768869537907806326406575330503882886644951101934207774635584938520448703730670755462787217852782728027526,2648463604698016819374578202661668431648409930377264733575,1227450119214851028485436948926685515353486250001753241883994453125417667586491234894898202246331573247368,82523053139773112162869903188932760959179450669388632322442014012637325913782511148663262646167585638162053242249,16764226583339792037987709406319392074739913400185170951682048773333804169523614104707833353241529483808912528854216377305488730775199114,169714663448075957775217938248922604688998581240931339593726686994652445213132437149155229842632691764660009798547178452550519834250492091787,41216391921714895419078755432701324,8238815992434152771530421866367891046628053804851478944020930999963933600959949034907666298485318133903105516,2009098880077712182611919666799948358327793,20398320386677908719368977985409985875769013052526572614720416349396790597623061452563705746125442302951088597005896366714400407459831295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 186865235455848588918980785635438375618329153247378759232986854062967585558431680840810989128233356172921217361240631905864627422578497276632410891080687840237072668983312435692585426729481817489854740185107765374509294510341778510831740469669883846325525195273225363915673228811162189366295251251709642208604328459333435670778909229491430500706745711246262652665483589271866366726283721675094818691908192613422132814596395069770063879373834184915266317001267792429173427925757145871067411924012140791512063537783020834772062933910979915600867771283460505396990663906554866840588909779742008333249792395067355223134541968763446041318381191108775936426272311207428537132493573647988870139939287323269568652248373027966559262270439595691362494798349531220454447545547133426845619039314581526275879788927138270757162918600605332801343814876798980513664391085370958709068176658746972444427947295862411355108683134926420798727768515928938079834353772118552197917200991010183695835374885481537962217821058354165248646859297204496356655132054628239917461193509979449718274025502646463241551752626955111452472965056589928679010819597891043641830413055310705564780579674378338540643625089938983882047955831961086344468849628465813816828432786744779268806948385658675403874023027023907854787637049657243549186847790023898485958035142041708770108107515488196289739528366325366778979990488822701833414471747331973762024507275605645295740560227072090919687587907296708172369942308718619562064684053283514969280093198796349194604119882207821492223693874920690142330298107244634008076389050194242040717585220884375895164811105376218338896431081903617059242856226530705856915173651432164737407002878660681509209618826446124940923797930352075046293472518599112992945819117434464798269449840057773090391501353636730877636652901842297891529288994327815089868716706007544939069476197365842508815404172507807748028793754656250056036695114099748777806410148741202783260300781934121268805987881825430496991262580661830527363650013471903661776682502161013602895793021439371136319715861180881955095683852216703144320666539143778402409829690476830253475256601551301632824345114342176191411237781788993429909150656794314587249601159245968123412754031103874739622518040949296477955341637197444822870523972018725528972360759234234875839002330787753202989008267100473214069215754675324455254860372227174529297565813326746617598689453907358083883805557053240715850888095035451988421326772874504488571453302495735789953419910098848780790428085895341986893298264289017526612852246782773430668759643560062641131595912570247547503046861794919845442901563598806088991311413324098185776431350685524713051078230476830508985791619647289674468479651009374627362109859415123610387896455375472569405833233896107745969854447028361695923294579004712427356697316203657007769257030358942788432790344930631374556532609888193682814949930329262757903923201838417685834845495558647862380449370893594971622482596218304496626571429670362133788744060896226882295790407150418888186065631044299399763222724329923288553154029434650681703834705172410049400122709208297435519512050066193985843342337141003709689705050280884698908644983999023983756241417446450943306175314923638333481765401674327833790132489568110333124007547386787102567766206041185580808124159867725541510327257838363597978047074953708094102991879577451742192800825702723244413995272733806121325770337756)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [122767925149711262755549279844282434085429516433390404357396593423683216963511485043034963645768507140,17256599659190691830528251532625174374204978716868538422861983932079565306524608969423148594339600,517868495836902060307058393636662553910304993573969681,67492380610020579671259367169462932270388802086698596155317804490937198634483218945887869151889399470531232767958,36997412994932236667391085199466455,8238815992434152791901778219076802615267734796161111331156875530297535502337308971958064447121579274462666748,223313372802591134833653373059733290195627340674077262008336401480375591305981782200000511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 40106455084033979394916730340166540969852927124295002413958546201583461969945866478528048526974809539863219172284493770094319781065771391084116050776846658233047137340412619731284335367463427824694453597536724544971952719724636744775177916955805149433152835240864344808516420373535333917352917454272422043180054990501047099522410702928960169447312942825536858523327390247652073944832211346558493051920323892750081327451840971423599711293149846695673313799153589740143135717717220490580538955600570110461673215390868665009264307726568443171632762709880373244801924040405719680928166796040107490306036367318905673279363037748353282302975680408781776879000496251171426242875572341148886344641510978172321774906103590395409268868677724473633510544569280839611576090824607811958425146815311780223857797407774742963572988397299795238181950882191934183783747335205240593790634156828497747188836698948411551850512105033692281110210985399242740247892648748631826338364421498454330880210621527083885055678222230283049662356833288007351073272470257040804826764744967856331518406480476331486077212781658134190045888953739794491377267977421299901180939740994855320405929994841680555126851646752696701142836226518704367763003627979027257038585236281706169321894242050328885750666850667749538233883023368905087232800065594023460208045360276164527133469290522763968928423477414617294078145852547941712009537574537872834901740420332015749811789070577882494376630846343024529057959072696333181477114690068339089899722643116266648422317853372446342580749170744269343477198373514578120193962150410565195461165455005935729824163338610897915205031220781217825636479306676551563065671352667089727619588954258494055641830804176908351366775635000318630062445113384835585206069810793137556983040201110406796792081131831566724848239207519560123584306864602175798909472243274093892900059862773708193600658706199646137068207009297647201009467008782023801538028978111721360080273657549151312581325510635944979362256451641173921316207588776060609896773901225356888278092352771599234117870258468995027676767292940153881637133572399443409242766861300266507048443725872908679964073501547163204699389886025925912281220522590745978824461953083336806036698332149782434444458857746437140058940102232534501840945610140965251047768008642362144425011434798552011593850958981638367614388838328124371965549732598934708872161215780802147527012330969445916176010200348601957202238403351391229768292328516485784858699451670121023560831895348164238420447628105063334096251262689296981721273716464022183914356147497430868105115974611209955994335526680577874759627458128552795997510483525209561170011573327052784577549789166632628452157858762244720368819221227960202986755831278966102841538685605220751795464)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [14986318988001863129339511699741508067069032767747852094408763845664455164308781546568433285570739,14986318988001863129339513135304748199506300554177071448030057955495121375749185020373471835824432,43162235423795835588514793758564658,16415096327181045538891184243112401445347303731,121319355462937779869471894168205012327970356961637,14986318988001863129339510595327263227758767836035604542746454454450838718718875964551266014700012,100895417901881143511824248525744726708270743176285159799926056001329309723114339691106315697729413616,122767925149711262755549270797142038887712556802115551803282333129051922754410663367804051759957123577,552909305936910246563584222185386768828797095646426362477532841775737870030709323347302654709476064389393005863346687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 355924368009076181191332163725545932036453184799244922584854831687532702982749911608418344112528999807277495855656600911188679332374009161112275822942616758045855048290335103539731165281692756971230690593033053334454656352914721786966851446458359628610763092205796075619595148355128977792326957600998309803227309331001247547645106790189353920982657196619863449681702576218856178501709352929710552742198107664993896585566963820633411553858481344820115150511798312369054060200137489871765224971839567958476758006655029454136613847391478628560018240840095178668313707617750880891185640331176775655240054843350382596338429862331495197433478041345122538285699774929691516948822373456151466539152428227430844883921110425141269526853371509249624160841653398343706674455599859187842155143686069818995799715298173759739748327867027812439971137711419149516712186126065405561699224389064258425505632846921420746051557370886900107529314132693924795740503332256323574334291091737448133269024995314107723285108306750479282228785974612444336251776365079275124575878207160868477186740328212908235919794739400472621425980447326646345802315389177564033164516416140393853049663947457115736885081556426921796312197271838759704836820496326063390387524284131451629708350279408713188722155975535518129697130495071093628007372371812890647488738998029591523648479906016167072125675584334780963240611210911495056127515005044666968561282625579922370450427222798428123443189371996286517430444593458214721460676366780464132095924791925712145467683028088469378405431521910515681796629523690687671705429670040174406736735421586556091052689652888312533314665889737476261902485992804809925777343844712011080989609630304716488748002890534101029807869872392367582557934996915001678238769279965842814731079108022402076846564106333383272648533239371971596525997625670786127593064334804114380553800431301803280273998118268023199338997443004451270766802171965685790031642965656772777054628213677394441810343886991103908431286139473349512907011838911438548986904932077177605649996500586646978893170364422591363286413693171492960796969670558242360357294732134583998731484494645968324140940951382311010926116822038135279286321588580071732288564154281296722613407517975862787040418875252641617307890761912803769393859330959640155208304562443709834841220250674244403421487056782542816022955751970203201799906980161056216969004418010559922456253581202831946141413677944416420393403139112209355302029135993191235016914769896251409802991440347492004924107448881608917868834167261210911077832879308245922183285028819200020974214470528946426606714320830994918016049757215686060295918783498970419295186313587598272680748587206790224084810457203029646197575466513404387158631801747596420439198544581244808756240)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1796756701430786462997815353213168618938982,1829384642090071182780701976968660061982271464359815007659479303521830898281112788639632433927,204715715824816203021845010916611597066,15239654607787793235099257830747733687269595493913945159741106082024067734452517839627,5890273409660319543640940662420401978116452776919872419761716536361313483971018810617954931517384826405626649,993848156205877434220896236076470518277372061660848922,40888090232358596698845174755016572086881276292314420528833625807956797215146791099388510876687593497656272462621,250666150805128495305511547344397895355946891746802835433009618484871693723656573719520030,719027515827675725542107251623146845640527023268858488602738223263706845255779240937671372131689885180801,1955679380531505415689605523556875189828505876338641311615515871548115280020715325080232633218,719027515827675725542107251623146845640527023268539717556154757686948156954074049120890729825355964720003,11770526647706934296315399770155766975106548925966199464866,222816049566174107430804470556232517886631882882640691135533813925270621632555956515742627,1825343890794241664499299993491712894137333781742506574112211695025727712404474343821035021221,365564035935388721832573460825753509514677253023326929797923502250100254261078740029851554415537541064298493144608906354536588227,5890273409660319543640942605296818959487197374616078331567243039562973533196831797857620576012129353563481051,324948757212915847912967784300220056799089130852365643595665783716317734215503025490870861997264600199824240325662028115371729902,156236766247998897137280116902663020758478719872505987519619755732093172806760922948585378158730382040093664128701935438471594238722165073576283142306471081113276290486536881617494310628991999]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 396665205670750468034892095706402060840047039069238156465311855173601230222980935387100658690918306934662896774061208856186010146680064505257061187056033135614243232104691813712028541260131673820909963870237402494087837182845296119139812470183427155631050257571600299740268742624996732903623581605310522870297634467943304612221141846314679880056115053634810649019575049316420960841533573700479892500175883803616909750153304254751963224328967321275029834997581637256925387545344582045971109277948176025199474762038577768811851026757495130094226161135554493488074513772680182738657652512700814437076245167785226051628901799200967570800034978172283055338431108406666150701617270873004469489600120608006578456991767574999813499971470164900696634095742346911651063622044134813946256120001680387493476164353741969793670900652469225757624536228130044500565589242134640476888771032737111576378415816532217767003358800987444025360103972682030911919591914046089191052395422502986359741877924057110967847470331897852097537650305979306177739436471863322080114742795495915779275029807173240626021169971189458400860341554225216143527466398988876632151259005177629182008462277321285192760712044478848644263680255558083130422878429197501141968860929558064561214665807428929269312332847652566124287292317799446332719715796936438706973383738749587962027148938345953096290053684646998089991282091848657262657066451766962008627928785582524565781690106296726160422886688226298495385158748992645052736328647304774520068110306881046849998852542060614601927384834639563737550469269524811689873654734189021721266537040083209665449504151968939882009098280669743081976922706959231417698302068080732779201727268890144325420740307746196873524743549377959670222783193981909404542156520383523546581761370792970318725830925165533209138528657800372006503172299385605637606692846917520140781976164799068507278329621681645983303278189705268062062394653072856880195184998059535374872309038121438013488118682640593640461318753368351376661268294983486611306941704178355678860330618343564942907160747723669507384718406957212818134768034558604810725258122863182353969622900330801717697573470415651326122111436684055553055800029703308642110435445463390748912192943319620953320460684194317448989601229493359720735171082808649626221194569130937068126017334099477964273822562575708614666122187758007987532062865621467239606306825638712671006218454600807993463009039392614821596230749430452090380773347203376566774495027195907826938676503438630677178598116579892140108117313014179428167094451644442045787900997898403233544755363918566311400604363670436011049828525195453944376120236299707005985792015820524717042676095758786973379704536346140601490088531796172568502488656327407112773872023035719620423277415761279193295483706312624)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [271182714559508409081389116220311348266,1520682234550702336923553414089169968723034327806813247,69453588600573953168116509130440249753911019726430704513387676074151859204476618923644874213428405440,111891202714177825100645824557356378747056210865493241280111866,29856964820279730287382827313309123,16821920623784858693983118611276187357299387224479544739477186227002007890850687133273209551562200,45397291991284356496392977500912940976621687453748759213633276695033924778213876255639340167443610817788861588954,13070103765463135331502226938910752933639117512372444571099,39748552508661528009665973062188697595047276479087219248355665232703212177666343572925680884718802974508068824110567608395230,36997412994932236667391087615387103,1307903432148442744695979880735859252753095555581335327496627348487109285541698591856682706403,10074257692787500871645594923716027685376370925048175598149762029620013380682020724201682219858669286850307557,131516928048843310453039279705391425823212503836376522159882037316503192170953193766138022383493162470,4660955911744899035613330712261774592828550616714580046866771406069042495760318923436906738353358747037967847,38483182627598191473486351598047496049205739052245714526356156198646942067367366680294255029111992311535508760040,4697654129345482357603314404073353619991395954602740928580456921053296854027491242318113980780230446298539497,573444107586118451855873340334652175448895158311796711638910597522804870881325678636428283151744850044394,4697654129345482357603314404021476049362991208614107743158910940637164739207494463794634014179357465690351083,4660955911744899035613330712261774592828550616714580046866771406069042495760318923436906738353358747037967852,69453655358327910834749500636076254405694221231401164634138702962337344267946298696949009969223673325,573444107586118451855873340339176187385241549614090560362777870068974019629477620967492464849481745147374,4697654129892361878024519461487884791427523948036251652332397786762081886459040308032137407293482857490654703,568963797815901824353210442801994501198169248818981145372903776314281739059833312509832527219672045692400,568963797815901824353210442801994611626110797468001744328997572746688978277576867236017409820059626481137,38483182627598191473486351597986787646323685018779481341767921232814366853646987320255135891307651552622845994482,4697654129345482357603314404058531327170326724215203951658331831898771341644009844921073557586639790817781235,4697654129345482357603314404028888552325573773250256107532489601023426677897554345578764819179874439584130548,4697654129345482357603314404028888552325573773250256107532489601023426677897554345578764819179874439584130549,421299992196071085025285667170085152918103199037729149610891027967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4897823459947413618057204901617132106812608989033222645605389652159502579834441318550848823777036150237823032342202242813147697122642349341495424020110955765280145587530854659907204046103817435185162119775491008263541374565305147496498422720816702690538345263130362399316034736658613614924983263893727815919915492333508669674256521704730311995889104033177708545650285755407776704225704823396453228738249561154634359730083431195572286399270739462582290760257926268313106428747245535618100798945666305260547490080195186402447569001698086116676985982965475099876055756500157581722844858679169106736525103744226018328476033270455108183949407199474583884960275891933582653487733058565474166403747181151145074097063277862342489589254154327208607097423347472935771077706362944563511183872732962716020779994027867552659879287206838015510708571644838755021424456548388734260072729479296518955249111588970269289582979668063454889854315285629881845047900636776072857275107976091472050788584386065558673709048692885081770594600259543005229662785186869117870721426013112353735762449117111746951317160817672263883224533521928357696186094297159741339769236975057117446563316148994832438992521704268829410167873512559814141916672908336270276914117036611394736111317627614950666755569778593045253194381154521371917137937850054715687422462975054851912686924045892013341724161429135772775112680335967175508277348165460038517858666362255547958673077774563216228471610704171786328770206058541524832047205498727554619507267601249027990629865612989215483099129243131509903011286644586836807879810278224128492839193462675154318824247972688272244758751417817385288524549282510159778714324796317300029023664546215999812034912712629325941901497779202970242306523576923615244715820435137538253631565649665664541141377351741247893757528441061756693802275239269113922314134253688384986555750777185405880182803719314707702136465690368283666900473963066891917665821802122806887411440802539972896602750378991935556939236796149611336400901422389523490697890560350436593352635533995378647001322375417888310737226392515659801911318114433533015534451514163973925753713726018234553862793478064357420776458403918786354032144284614209216162117348380766690449157283651527286035247425035026474644658344042781643424453608182086297134263303577907257191298293669020945901008283283995150432273909186738461432936652758179575292554716292660343586577983921122534076137930783825655494447426633589891995287345363939298334004633450585574850864794635060652319201746614205431743988483950099868055363494346681565695032477097613081236528413146203035342707962954199241201886297149083415156993652735702168110630936103391460129605322459281560098320784273712294263667435104380068089915762296884104176394280124399400856578393827286126897042394522274276811226777210315439051974167638006682916262337104586042914186388401181708048)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277859094679656634524377340962860769398362075331701646849,69453588600573953168116509130219151219773176216220470187397695455459214199112990914044598821320762888,289791906777763158809924283651164088096,1340496007769794522076275011750409303329919049879990307506805595676779386337911979155617064840,43567457720965612307584063237171082,29858014593433043839522367312668555,4660951431707867745096526107793114323958863751778420967571819357920495827203499736991284293872235056277333901,3654487257295893940274334902160,402582038136814802204469139,6771017194426152065594368075274468410937676202339634244297557949178192969320250225651156512520259747413338006,60127351070441838501715811740279727110810772508814532156675188526630090779532910350150878177559648659813739636631,69453588600573953168042393144862567245347257730043246859115260444297875371030541895322443482646292377,360820050377098394852175183886048311484024031138081397816247887029091717798747413349757389648517539756731441940831445929271863194,15239654589691303481470359914698965528195902081520323411399665998363192242982331983771,16020925485314092432032731616082742223793202354939104125400125642153137594049728717652757804328860,5120268714971372010766963156893,2466248599035781687442994735079,8478221264718500142605012065695286441756577585341688240139590329177628462081282090284255690205180,8478221264718500142583299944441231353191803922124419782606843315954439428351208809652949484677119]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1358653185078496540306688002869438059962914715381899217245962948529269057999883540698756936461276439457177025858526824145065102580580174458599183919770963176066755704405313041219594485660134599586557922788784349882672287279200704649274593298078991142721749148962845579691484567900577432259215034514235088582518236107610285433665474775622923590745734846872938738427673627149060658529999402127155534039512506278834359817068814176166349875794242544769474337459665226782582392991122491129106033664443084667926711767152561864946941622524824908858570681144844846224647792205844970311805561005737070663477551636451970397930398674196670495738250269807851188920995886417533097270384039863681122522738822617091603732150678192003121495169620258965691043866587068715582770486936183599790733166352897729181113702011741190706578997466280024191305390536868237483837672663120773566421683447507859346419349583114834027051637160010979028576882603541412862930560958471793438962494799226850094347393393111130810230315530389644276130437801252650248485853371917703692096485755508308405419825932932980431665878279377594234851262090013610097751299218960371148977775062614476459807501005748567833246363378457405857084876085691641340250706812119264435361692720991948525054452501061145809760071663346107477551844173328473152975676820675794751354685301536777025503548491720487861335517224994151318336789644715304649321226387973358679586344200474999878863720432054951438342513370805852364724497655587910662461718531592262542381308541095447248363420644239127394500377823301416521651460018187968658972362579903364285267128148287028489004695510013486057193432492916727908226767921755902968425016164110523768461607535899313972343805713197338245468773472153978767116158069931026352128443641066915825901714639366130777764113272795615868315454133645996909924911787206354540860063953402236179261085985594783723096061445678738888799643006668071863926733767061028670256613215436371324617669101973361797836783215683877312557397948572950653058827152346764959622372284276729308399713845105134357772025588272213499235017820561582707239754724797037564433789666088183648465901526973508793628753897230505430582386799114459402684203202909108382434183042461318239693326218849529278694083815977139429635611537725584128396069981624827212319526233391454635031315839348649741075927819084019281603672131124823190943150461122064885105435592576361910152836162830438006899179779742224967924240913016618073159804884572412100187662552582245970510845289898033828592927702643012159212752075609333216720323375466041501142723915851657240220817064613802651356041753053472562176168732111801322777195084309510520144689835056796761723493788745453939279491088225351834304166238830583925956155402258381092768383197575407948605622058461027806469961454971455994413221265971827008134183975879758576072110518793048301500954800889484701455712128051642287028943399482871326966580)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [60127351070441838501715812237602970931291678019114141360751273406585581188675931958005733536394576300734909884436,70000501414321099958608817951791375898681602371946177303838569827392881565454295948507526017600727066,69453588600574450613006893116523263001500114325285947828337334100632004436526757254156970757446739995,2562385147831052732756653634395612655788735375407855013643915808799186685476155190067919007896831718518864803822624155676,244588255926579839505246684027558602781,38944762041267400769707977877268510,568963797815901824353210442801994280167038270259743512271191407878566482988413960425566925939068964546591,220660610143140764863012393888818538528,4660951431707867745096526107793114323958877238335781567358454304136985822428229294811531718786202293952948257,1904775372324956322829607323185348037488304844430396761072098447740845191067707426,38182514128550852567830741875041192541871011854568824566471009681176494088881943316626375016497530772502798772259,15239654589694837175586749433023473956879597081167334892828350304948379250892457748516,15239654607787793342939044499350292865937655841992467854289683772186357658866958837797,138898965994580849258360954191553194392982073068433640214043484463481698763783547719815647274444367910,38182514128550852567830741875041192541871122336446722599800457659490187857334713569284101219918992487696864225319,15239654600551892098942162109884375453166656099274747337396984626650229624455416621096,38182514128550852567830741875041192541871011854568824566471009678253133964180683191470193593086074523392791390249,16821920623784858693983117617424713419458201833874700571585521074042315898315023189869721324464170,137805340632189342567592342716916163716225046868082126165911588938670770164021598204139860895689975851,312791155741088584235669437440337449303007329333618501907490634928952009080509990256190200659235882977798853180368940,78314464831442403018491937545451446955138717774550796390821364098766670407468258080885452374695305205788346263597,80569065710905282917265838918369210501419373021502783466700363431437591071578282186610603413144683160699003840558,79967838809715181610926131885591140222411198288982253579799296942725345561148942425083896469558182372722828486703,9853439018091163115704439169502408211812917078202260221854949698361337568659812130768755397743592310550145072,9706655106667798538961346632203074647601936918895490229935744012640574504590149103052274210344544266610649137,9633263150956116250589800363553407865496446839242105233976141169780192972555317589194033616645020244640901170,9780047062379480827332892900852741429707426998548875225895346855500956036624980616910514804044068288580397107,4660951431707867745096526107793114323958877238335781567358454304136985820434387311040096665810703106365827124,4660951431707867745096526107793114323958863751778420967586793173927138510022546352092338671008845983725496373,2069753395206318165007522193231706119484341802320358849612728426415399490509228355339423950902,2053457107395612633542529753458642657845888755065053030903226867469020437537039470962522826807,257251089634792566357180708745938007132028212709439587142547124292465773294281012838654302887656817219493627229559794680874510392,1191613656427192413969727335655557218527960751786563595813653227775659920303135143538405291464273581680697,2562385147830997682058604031511244384690236041901002767626163281337974858388340677897551991642245329918740726065580320826,38182514128550852567830741875041192541871011854568824566421972821042911410150099249528710714113268252333838542907,16821920623785708663506467517193007849904307371076382014682399146092261397001223754027818161383484,4660951431707867745101500008157164127917509592105271963859226366542759853735478546727913256574983035458529341,38182514128550852567830741875041192541871011854568824566471009680080144837095568510156664712969758165933339289662,568963797815901824352603284642714150873886381632785835859186316422971901989624182010084942113318291744831,4660951431707867745096526107793114323958863751778420967571819357920506716239160057571823593037623810064492608,69453588600573953168042393144862567245347257730043246858892133204944369602254310064628590480363464769,69453588600573953168042393144862567245347257730043246858892133204944044994566550367257258327965542466,69453588600573953168042393144862567245347257730043246858892133204944369513120208793984041483986118723,9706655106667798538961346632203074647601936918895490229935744012640574504590149103052274210470653853612222532,69453588600573953168042393144862567245347257779113037547411693428747414611698523348890752867889162309,16821940995140300606395549648047571875190634308549310883798887150419971714330951850296406232377416,1860309399260441389040316283259985806974035261626231974080967030600650999512279113,16821940995140300606395549316777230493586262473990447311983540362804569587835398755895521992353867,69453588600573953168042393144862567245347257779113037547411693428747414611698523348980829258483083340,69453588600573953168042393144862567245347257730043246858892133204943801605651306547212170960950110285,9486479239532751673846707826254074301285466679935737221782255836430811032023992681992526118060020894556858446,371894615992601448418451271687478812480484863621123322035444402463367180290381966047853541990976909205255518995720271,16955440184885357516188013018152290264840413706552424703060471607659614177114828742897439808268368,5376637732641374988141286133021836153924823271305581894763994586074784255260422357932107591990194023984513867037186041937,568963797815901824352603284642714150873884735324514278269872213559694176565463231326728896492098933598290,1955679380531505415689495095615326540807906920244844879208276653804560553835832724692651845715,9780047062379480827332892900852741429707426998548875225895346855500956036624980616910515837205860401826342996,4660951431707867745096526107793114323958863751778420967571823012566722422200486333859669513808654985515346005,568963797815901824352603284642714150873884735726494003588396592568298820499034303274113047493751691389014,175401428183083481921464366653289968014589962922071,4660951431707867745096526107793114323958863751778420967586793173481014694424274791034608044435355779110905944,4660951431707867745096526107793114323958863751778420967586793173927105841585769170167325273869599544424114265,38182514128550852567830741875041192541871011854568824566471009680810895655761019806999230300114536284183295273050,9780047062379480827332892900852741429707602244785033648575221459525246187824773652674480848976939105369827419,8478221264718500142583299944441231353191803922124419782579606104119116406939856756240488180328540,38483127579148363878216738330514470411625299278023232830464756590550424330235847813417685386827138226791095838814,137805340632189342385467134072631351807116869143521791680542780575529429515632212935675191025077430368,656327848222824095232090592409892108633401278235544664887580110382597514976998936002223868678834324360551322454435937,2562385147830997682058604031511244384690236040090647026462930006378096348218713279205018844832075279353870386330851190882,2053457107395701568200769256920587856616539397836089731530883704662805392682851467710492158051,4660951431707867745096526107793114323958877238336183547083774656374339215644935689833478347453441045635901540,1955679380531505422021874975781055978034445162907464839933978940206778899743669350125401122917,131243588457840306369471551701568530057309186616209286211597485777097795417010324747144312606158858342,16020925485314092387561330686956867688590060174101376215689277783611469170806950997939260426922087,4697647409563708889297219607210197774941902026156690620809409392024693903120527705219619985216890159233083497,100895417901881143511824248525744726708268131803871548049921248826763850182161930841008837905438845034,91052789640357589852147988503715430564178869364852092086005281097916952295354081014736902947940182123,568963797815901824353210442794755838959062716324229962146315438471539562542559202188953354138746817194093,13384328711061180567543245420114343981117004375980362516948482639797790369973301134051211720370490,7358117004203735527699369305395313573225340538980307513393836910337190025647266084532779030337812629087693257,4045165139252812746599952809957783156223665064515203630247031031635742278842459374823921332730763114366810453221671283159,493794873331195915820779088137254031096286627630796427890077410924395207528466554963277407344282534535150383688428030,1229731421720799709922557461332543213783592486629816999162595275266416606615168155390775242933165026454015]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 197423676555551910785215415657896894648645565081852833251924590907252138599518124594265066662938814957535047632821465030115469480088148529132738742093272881185549775575768116085576062847511132005304084457691098976358664992893638318657123839039968032541897003089670312710715142994907632050542867212819673299147927898779186353931518942996228271021874018330308219737106793072364032003383280690480681348751602015907996449797197625585106058932226950420333957861785196850183125556364547574839745479765264146458991323335894457878728662130354172635675987847747330503777534705672875105256339371947496676773164814105031552794093769958768370064505494160708762838047359740087825408562183274860311082984492593323332086901209019922650962226315386858831178233117035227999453196431620789047030777486134225046762519696555508982693671289719212282550537490365202539140899157760718914889190560193889561177102629781213827789565780729065321705830696891230077888487608662516687781359937204441306313550065872955826052711623933868669096685423593717499070038746797989213702254444086242299887802841696606416293126910786055381691485083491284051066031576977097900192713469622889055944162730407628373062252112725131041462570474897001863891699386930890939455872371629436862931847147604517226385648830940933979721272558313290605362258280989892975892193480332644136839475891274487236597124326034253578069439376283326410715972728534870326094585018370341721031357072006059433601975820608017744427189216474148263797867428453523560470398781265876537433201647317320632145720575901253229461993644597070892622752224963853681943418455341819047668100837781849236175371457813196461363403499249001856590631725676868191660985096042666279418513858288317778714302905153443116511071898684416132414489067655969994631201644784253008815411936396794069039968117384743462292373688992785571576637921556100805584756139770875033652007197631865702196637360270448566930969564997017293058663401151796193127036089436292232989649676213462777837704761450307213917978775972447903786552758872040408412684730144132385345304119106113798795693654444786988530519087531316677144795469128385327227053392247687843834873811706248759530777409370060944315523634157085802914458785572633405454767704912895361859822208960598012269731364043580969994844258652170449442039556069162948950285740291703160939411506432574576834063994188559545198325651251415602858016228289065110941107436874923603949608193245410879683708163750318357716262956092535294137031924914855634969873484805613682969848326091138883423339913149098595675999980125594398790954269799751966187505810668854975300316720414272108711525932031422283303520344544119065912382613799059435913106763479648872582270059415688932333236825888167912643673088845957697969947110672095935486633344510829472237593865919535489556096779430514585983245996755288977933454124779104742475116947019145774992863833852724908802403747625898364001989735878628669567019141405473087401788582380202937699788173120765051438553615487424021047641182083816076079040073742904222532708559503962643346203148569411022306262707979874523099122908146713310307598077690999671684015946944246629544725206582580644342960905874)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [410065309495358600155346591783994522351652907795135623212903276606061753905141369680884724392843197045835379062712949,2009098880077761702631933017050561378364112,4660951431707867745096526107793114323958863751778420967586793173480965694428214472690118057689758391379012400,2562385147830997682058604031511244384690236040090757521819160690177352600780417917367476063221923721358066139432545790809,1633829188361960518498931190881359758521330498567885127598409820383810293503832464846026288099,826535263452210327648864243922900801194153928100128029080994250762891701527655312439212844988069815888869,312791155741088584235669437440337449303007329112627810847526003367087593086492349378282350839625658376455709482134506,69453588600573953168116509131102817394974989132747916886988765244408908375001090650825523884460190699,74648409204485000419354221800333270324030098633152998812812017898686258016049006187104235178996902893,22149649170892095039911703717653487,69453588600573953168116509130219151219773176216220470187397695455459214199112990914044598821320764400,336186547877118951632323489387878861125450849153424783504672755783599868990228798733841038448725235306889932102020094,43162235440721239784990568594549759]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4068994404240176540716856360161198513239564723957120336499869687980143959601422247366745880602146218481036947592667698930050109392756532689898902852907054868466211183203682844156952132919936815134545978439157916965910657786083395301267979510404557952474707687938500278226637606136863947033842323584132484644317958398765572350087889166489878917734774347872826865067244754581624521945202480832642032166865049976120853263484099047397673333764782025126203939458726020394330858765476835234601061187243275599004052665243511581994703419452613793983556341730344298366461804927508569031703216861520476724502928686041247435295929172382280422718709657328737615711671347142902842969850228130329709274571596799632880805817557811161435475415894736054860722925797328718663441564082378097451349344237898865169851356460487914851098773701301493774169677192095536161199264956536439255809309422823075099421740436608140240898097947656799497397519175104977596874042893807063687540277917620463223125459955736780389326332255739197037566848785747549383067702719878329982416584469236282119938151504209056973662441559372041749179811706157956908531005750543773489016528404539661627721190205642928713483724840248871599856247440305167008764042693272073132164680737519007771406755498993449571012737136476412463400019285168745007844473595905176402067165742318504728515156303262511321746631621177018065194237247371820809234816766062616294430922249776157147832946751237481894894678500549632139848800317813567576662315493100107544993728353771882720817975334566225944354639330494096164471781428993496250592873337400108874002726583640314014828821917696707897833091783435507164476807782092353290480454640390760056662001488141504300538289241054660374943015250713319998998791852783705428237382851379165689201898067436969680091536630544164562693378874800915205018388203829022449572887419829605677230641727286048725526530768847778601937881046820864897627552165616785872569863019146448530604996058422947968880659745540609230799023478447804404439549748636856623831492630926062000755334008081408637518474012322692048048678116145702986540190812216644440901352838722124817427916543201369418976507664931514591644929130271002295483041611883571261898985909340900093042772191308622763645514089051479092828799492526337621552301733706733173882245898135486084991408517335195675396724732996972010023678497890410399402601230981899248062069952750055722198734489503962087895535128003591242291217374844888501355125852692950084767846712684257902467878258848277740519031650342877202738558523285916398288561552266625390741616860433786888653168670934724272541676240547991882572616614952943716438429867790840829584593175488407547292249183198273079907719027575565832759790061805458552341579208827565772478720963024568296063778078435724294592724413247816292033848463661975701339715936172)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [26936109636613862862281541545405460,312791155741088584235669437440337449303007329112627810848530511284250404363809117297840117935509468799487192946813980,1841224635652622477078496604368988118895677158782084547692169346698941515374706497834682239851051387088435999429315178372921085242457,38182514128550852567830741875041192553631587683436294644568682693813104165555214898968862557119500500194520312922,4660951431707867745108959795920786632384972500914784924906860738154766493209566832895668644002246455262817371,38182514128550852567830741875041192553631587683436294644568682693813104165555214898968856511162164796147521137757,38182514128550852567830741875041192553631587683436294644568682693813104165555214898968862557119500504593640565854,4660951431707867745096526107793114325394480918388219561104575524147118350393924227633895227177860986369584224,69453588600573953168042393144862567266739620542350702898272507250506895663692561432967477100349074529,4660951431707867745108462472699209993851423442397415280743878878776739115219763874963759299623984144507317346,38182514128550852567928533528655865701994960511063562908289831017419794744179801440672355305653050344994716626019,24957425206979715608116861482302066129634361463150244668243415775216672556360204458199673479642537993246682971576879538089060,45397291991284356496392977500912940976621687628994995372055956567809912099814926395476991841328710146708813753445,69453588600573953168042393144862567266739620542350702898272507250504786273281903999143178577601735782,69453588600573953168042393144862567266739620542350702898272507251836448178031135732507975530208930919,69453588600573953168042393144862567266739620542350702898272507251836448178031135732598067316649995368,38182514128550852567932598648183084092497694767933838105562962858964369742903549167441783397948658377057164700777,568963797815901824352603284642714150873884735324514278268044444483210643478521997823443504324497895435371,568963797815901824352603284642714151049130971482936958142648379396135209150725356352055225415866366667884,69453588600573953168042393144862567266739620542350702898272507251836448178031135732507990926056074349,69453588600573953168042393144862567266739620542350702898272507250506246626585244579423834397714001006,55317535860921028050998143541690258783077469872807137814459221538878458552830826743249790932333367487989047995503,4660951431707867745096526107793114325394480918388219561104575524013281192821710139810908276474459391566916720,826535263452210327648864243922900801194153928100128029080994250790126918547547840163688856016066594319473,4660951431707867745108959795943030474204767061152670644624535361030145741955805335039177744497503117374499954,8478221264718500142604107439998119908979830937021307865859486657503656818792473340026974803963061,38182514128550852567830741875041192541871122336446722599800472633305882235127608344649530858422493651415553125561,568963797815901824352603284642714150873884735324514278268044801338711233178770304426229188697345579134139,312791155741095304291583695604933185521085861255841676470204566503806968397257536450518798959694512726883486455147709,30659625998728478292061066498973484602240620095204036626228798509003606321328681168064,72151925796941502243122447249108039813196746962881249453040524621678797391493640138119316021242839869346575133889,33103031854803417739423852861369538,10036473376512141937144082348579855832362429657,4683695554794051466564952985584434107987897562,72151925796941502243122447249411826389547178944325769446565593590468279186510261880120972600953758077375010155768,8478221264718500142598679685815120712319351047099025620178864626891275761336945668869818905898280,568963797815901824353210442801089654402468575386484617673707801379411489836819124810991287404928696429868,2562385147830997682061338428742614827260535075312644982909496607074016085341446345889116408855315398831611304785590988239,312791155741088584236270265289555948700750689847077338464169927760794490218761890559922263734776451683446738108132863]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2535167496725132192210529827106981645807547650080518023669753394296740412843387909390092804252418905308860160639264095354197835401002158452280012353111606735057449979266372160536792130293738865011032125888055393229565374141364400061633485160109367866878515774469938768132118914196130324930644901959475791868919679536845346819249989185192035802415696241654510256432567573421933021075548656821274635084013659106360483473841649088358693097787208012631566927367677131900368480479761971071865719295073765289258578327505500462944154282784655788412802014889668701687146069837137213740184879292803995153596949985974129724811951840384603967859333783553930696266560849389879436808820589913660794829223480383509319294966488898806803236235321802511528109120687877504818167383270709701489303978868724441277397226976141417747348302872020085079830630084072012682021529296167484100617822334721104171760629183460887946937721500349210070990900335206665439892627750496566366300565262098511031498400722391891371234977012763889979623078489408343393815405453580657640776714462320859880556142106262237104002627365591120574092607557357000420509412263720206706719486808062651049481747497389410720844822229612389859115808310403678174684324303097015480819631007517215234572440610689066844545234065018589126973116464991919399771742668060564215197722548279017651613789631031941677772176447559688372155589269543133908645865121978849666051545087191395401618019510522702888924820559383824203485969824954780172401156789204770376512732053400146940627125813361128765639356601925478815363235866212495955416142794581354334087705751366609323074856890478134110245150620075443112952004275647013834199396477156826143479960664582237965487742809709777645083977816311361040816783468541355447240676736138918088273402548175738355569461092130425251758215183502682762723598907930302725898410870147960506503849948287830817265516977387090748918171524172003687010080344393084723701400732764850926504355238460018617275759667115725856649144851110538013632629800380688943216548948134567596030557938599006732698579664237109263330417195598591997485519567711947322452934274873565092936415448963752590466934426338883992994281787293641247533682604198808270815931836162976990971726787665972482867435549498451771418548745741085241893183454463188697994951374648925158805697229996897847700591291519003683138981185852610189789602892701074829466388885308051818114262569884247162080509899644781542371600495541056584914810557236000155780429978895555391606809078344202787872178399669019680593367864993736297413433174140796066472040000886595123562212443707955346244372639436657368913846607835321435687178349791073415156579375111407413576387266058345064705706765307898256357375757970902627332271698830817257722043767569682652258317220965262869447403666165923804505384275163487235973344972173982259426110209541882861505636202022028146143594351579852773443779411753917158048008093553907672702207423229988767815028491869226899845043673910952)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4660951431707867745096526168634911504495148448752752602756797259210215047772432284719536887187932244286221838,38182514128550852567830741875041192553631587683436294644568682693813104165555214898968858930342167770290702102109,16955440184885357575473563480653759996608505609785962583666131879846585383991277870729975625264735,568963797815901824353210442797471151681205606375666979694418038131020971365091793399317307214249389567584,69453588600573953168116509130440249745683094665863205452711823773820754593090240083223072048507104901,69453588600573953168042393144862567268386330401296794073941184390798907439940925520162107209549983370,27098418441924832443454392860356238,38182514128550852567830742870780468509891135119127395694412051751928158044867725527535436132169990800327173058195,8478221264718500142583300717679465009167596228784277868119880489399441639340614899848621341126498,1547507725215742118025555009304405632958984061685411685,15577732467927930598208705726164842,2057532671439533622632191364452028726520432387435653455641605499140016531285906687656901488497,4660951431707867745096526107793114325394480918388219561104575524147107442084376818721784980117126525634064243,2618983257210600551123058102523333690699648,3742630126797909947761360656592021375538416998283665669139482399698954408468721539,69453588600573953168116509130219151219770363976551325697786994070363124163220203506763694378299010948,568963797815901824352603284642714150873884735324514278269872213559688195039482199205300703257335861194629,46299132343069508455902538050444296812426273753326953151587860976297396371403208770736828081117797005424353980294,26936159182021465998391956910681991,29856974723800044120091452048322440,1225155440819264731777177854727458594926473,379282492154425413270753591709239679487396034587254400217807757117828271074556868309043023056927596046411620440715146,536890516940003334767844462988064420396135180032685593227298638163595098648378898191612882000368027685271928259587979,379282492154425413270753591709239679487396034587254400217807757117828271431461348289335488583561126338051035671670668,3307912407461527382483278540686,7486548446389409315722074009002072817289550234807203439749712350049314196696736084696437765822074534689353615,4697654129345482357603315618189526452112705251388439578805721604912595724941574221450587080125255404943945620,4660951431707867745096526107793114323958877238335781567358454304136985818439815120899174832265373809622757271,38182514128550852567830741875041192541871011854568824566471009677887758554846626530181268883895742319101778964376,69453588600573953168042393144862567255221490473705016241563659949293932818777777493596576906343460761,8478221264718500142614058322666951769524044068545491982940627046729681148748436129245869868429210,568963797815901824352603284642714151062620819049255939809364558466401338319815664642894818207059589312411,69453588600573953168235080229598163003886912904869366239217992454487823565265551519096735055172710300,561516770812749880994642775885586648229149975638551347843615740197036825276190901472428976980039439438525387939884957,561516770812749880994642775885586648214328588216174874829398654115924773070972343435226984782988868685512507345973150,69453588600573953168338829941554852238172382861403411013270176727216708136657760707870636731053223839,69453588600573953168235080229598163003884100665200222115428742535325759895433943756893812886111104929,568963797815901824354181777240868151327841591721991473116807307895121985389056302087268786409797383729059,561516770812749880994642775885586041130299767675840212497552771766266447318835139641626593591610825277923380718317476,561516770812749880994642775885586648229161736877136571070631866359377149887404532834412731442720823456683161389477797,561516770812749879627544286630704900045383185329743611294259077294450293960436372395109724531561556529878449208274854,8478221264718500142614058322666951769524044068545491982940627046729681148748436129245869868429223,69453588600573953168294394728414500283291747756374450635701417580408080286609822314744064883663417256,69453588600576937472037386723960487404578589107713612432826377815892445269340326534159508581076021161,69453588600576937350620580959852420472112219931243680767675950375133725191102050925477990755750490026,568963797815918121637610378975392071452943520679166822385970601864702919996699504894238305912389797785516,568963797815901824355031813461364531509739285401565418585620042716990276331656814775302075059104076902317,8478221264718500142614058322666951769524044068545491982940627046729681148748436129245869868429231,676028851321021334838230157279729720076702746459587954078936464586743875894641784846322624385667113288262416892800944,690804603644669264542834797317283575253607648686012496579417074613336021558953238825602974231248956653564902389166001,561516770812749880994642775885585919617145937077624604314073639035042807377074369703810095163667056013008929206415283,68544527687103256857229462169246241060676614578912602583057824554367281026316283329474719761708738925605760905140,82523053139773112162869892246060756845300628229918651442735788379073653036274423321151365782886905190205184126901,4660951431708034627252741521014585514112536725344641482238244081354003327954190768181027053952938097734954934,620620080775840645784935125687792442104468158481366393656367922982185793770742652345317640021253397685169243885252535,9247955383469784305901889582725160914152528871382946244798409840226939172714780883586718976740173870983655352,561516770812749880994642775885585130333785249779794456092135920826862978327979272936045479255426299406622495885864890,69453588600573953168235080229598163003884100665200222115428742534660740001758986487770114443186384827,8807603649199690506409906662570866249578437945783403270147656429908231889935349400519578051525949853756665788,591068576128544786375659087866684358732037093742002139196036832139546171937152506933813000205397937035015382437572541,8807603649199690506409907087529686423956672209415695387792417257934727932590869674353542681911262242396024766,75909557226681997793133125826613244087017957932018570604751822966302015997410460027266110275989385331771195895743,11389382627776082268863802293630150316728519213511329718871732002965878182808841319347768973358096210327214609138582809644725482085224355882598510529,69453588600573953168042393144862567255221088641102260603187722972605360999174995766850722267903668162,502413761518158160809125726468552810867418702465720066479246463084960052217811755248722218964331883512382071838453699,178648601638846088646888217428755915946631348977627871574251832212464434732639973653497414524100863140462589901675800534768077333910798839749,2528899519904839966203486802522566282777666228873578544167952031101687882837538094916195147103559274593069037326862232237286686306249,353583409909824626452426484877882601418,4660951431707867745108959795920782109035522935492902769611578967971072774030329996967034193659909416281026509,140908472136508109476480348811873791950,16821940995140300710145261604682882974710236876333676320328793410833917093684947121386570389762000,15578148459308954308956952320290769,1390277217258758329708133123558813072401645306545621320372353708913842008221389995152343296983604038950747852447126663211078583821439065294745558,55317535860921028050998143541751100580256570715583738505923553631561963027344880776491588184049529005097332355036,20991059131031533011424084226140113999382413640422580772189503220504805203038290925020783865645636411661305683624992469790689,27436385089943147854186543887391509397263484579057761247339387933894120394847622364632773978808686272071823370053840774737891,591068275460045739036753566709294480041742250880033054310473697414778791267573231328873219888463913908743569986924516,111816071226346884969675814059581362318398617399269,568963797815901824352603284642714150873884735324514278268044444483227925065178830402240323957662389743592,6770976878200507004099495886216403363382333732760090391551632126083756029708145012520566635364757719253889001,140913745701660391481752215175239741419,312791155741088584235669437440337449399349966302710125728306771284233094693241301733873967942949268634393117863292914,38944762041267400895810966467162099,312791155741088584236904480159419759485323925691359957223747516411114389997924159582138217084528291237811319986040831]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 467591194056520910789648490263695293683519850810841215888894374102809351887314842933583147077709026212951913463875377742992170588318454428914991218465435899852646900445233882789818244149501342383167160588426054115628832994379638946325979531432283533291898147430124047491558454474804450602852247445165635990525073066729530852316680016432545412684594092690935882115941575948914263728620931822124397726210911865209164317373964598324041737126346193346370554087032860192989393010276772725341007424836139496789122442090625801246124803886479515008232543993082129132410457578422865113417408421845943142936998717563346798850209469092711208208520081073187466457677610963473877248226630543962095169023512959088725794783393346543923199391667444574145844776322002723309103059613380029530548332421003865714824998024247842010040335387833796312434161612085004587766776419449645770968599939375282882669109528477992821416759941036997692605313332066427349080905337578224598733694808695831128233445200187551727764661562789358642261659015236729634921591643785389727774941828859789891686708425735938029697039454177630273064553013037813895813864403699435824800409627528159524172922507962971536508954777681135294039992452655764847763189308148759756620738651617359838818319297099662896642062819110355955198618256818458418530181007599725632085637331556128373748825174331830604369438905609175276063398287421863991504110506677354425644224019638859000471534877291359988160968523509893755208160414321763717719307750878731622294037923831107244092215237577918831686302066833744187540666166443586257103471804925357793657017024545591042941903150751816205166029911424707069152148672358908397660009158321747877798304945618314730142073458445376663900533691960704284353291324642455064568177827638840267918752257831073183780250347138292576725887999562276523160062499346363961697979985282935714085107279420642053982418982316246617988670467002386044173596083376915888154810718475982431170050051343170728052752473395393190064840318853132987268519035193731890478389817928650721335070967038608522284616621219863453168360905380492477143327426939769240931984342655447341299589661402167855941946018981434154514021787602943166606335937047721805072859683881781417288528840135263205736254907281587959522680254614636647482048931274490566987596535094266835335758628301545063967239741480634223866418855421197674788973162535967639612189842340284723323878782418937031784204701962838293977139565889920462528222621691227098829223990310482819443610290859606907284052800099866824618689317132357175464815506808315327322728660383133893896454414803137932458661308276062495131876619005239430108278622700626737598405667387403271865593831447304501440529952119093468868490296548217148266938742567007847699439041046969108312280127700162239802180080040714031303597980311576965231172312466770729326026700256875491119563791391161948853966671357648629077474603192443508989166508166765117987175918923430117883390285027696107147181305523212210612373972803074256652805071489465185672171398116724795539253511292622862263663238381711061969953968296217317611143740179624627372549303673596446593497602069613007176294251871874002883320210157598915855887604204006161554001922137490982736)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8478221264718500142583299944441231356004190722814550057854148485204944725628723049426121977344086,8478221264718500142583299944441231354397154598840944365425251458654044503318768456339509391503447,69453588600573953168042393144862567268386330450348625465010322078418132119087899684643012071666069593,8478221264718500142606821317089619507310414172957686308498290094541970619833389309061696665530458,68544527687103256957353854478221026393350657741232284525073077895010348275265178641995451317451485525170475610204,68544527687103256957353854478220952286413545858867213439642672334749322182474992632034466064597720460767506051166,68544527687103256957353854478221026395161344833634835335770491498947405992114811137013242657750796410323143340127,1034939119228332536940192666341180635928228035711119626823807012540214057412370222891833340001,8478221264718864437504563809077207935129222303187696830179001198229058230194079618517601636954211,8478221264718864422683176386700734920912136222075644624960443161027066033143508865504721043042404,1034939119228332536940192666341180635928228035711119626823807012540214057412370222891833340005,84326733843343416081889013344394967682325152427491759836354623365885744819208159036328457841897297044708121489511,10073614885226209980819078643317963482092361844472491631193333542367389286654592690540011640208452377225834601,568963797815922195709563173951975770765690518230547055937285654462158609369408022533032318687698013499498,75759287204082110081168838584935600842830585752119921100630849973411351778655108928871752005716198537823885832299,1128900803646213904529039255703754994403384871994988555273243388699577535731784745605016195981061755351148,8478221264718500142606821317089619507310070881982448988699797672687831023069670766929407538999405,1390305496554697542585913365921649208585024318055582241073209473018295676612407387615694454755626978799708814592111911790033354311553714061684848,8478221264718500142592347305934954982882124508856363000218138924604724990186323586611398261715057,61329804872822041114395230281805763045339197078334969052642390513300787624244599029137446068370156071295383613555,308703554675883784936949072573555454440633084579294255879876956921592759135441661977074602917914950511819024279853878042152775796,4660951431707867745096526229343318909898820204971605919728033661124042730086392028720051744214466112358822005,8478221264718500142606821317089619507310070881982448988699797672769257769512148127152160267939959,68544527687103256957353854478220952286413545858867213439863351692634010178078594603944110587038818894361944764542,20991059131031533011424084226140113999382413640423485618742564374334582454825102615806306305843719950925809945280937268981894,103123193531356989406831380946014533875199492776368292741812041370681471663663718476274261337699399479440269028112908322028964099468949691716065386672263,1034939119228332536936437981509047178786810082681105859688832035013838424035896445835851968755,315254232085284385917898775259687544111338713064570724257269800220913832584348522752122580404128500059859116720501126,324959913339345964499240321727040129092768163859778486016719714957102817393941604099149869675504597798792552687091989052704010639,2528846719794584563485557399836254985959777821039413963979169279823324388773766605750974990785259286940629041369598722857901177811344,2582562669242649689439426766927372794562413783331775875048676392730199866842378846108390052267386396311544886389012279747,8478221264718500142583299944441231356004043591268543571829525931770458634224606987922045759762899,1075146929833946595020740574217245118790812765424555223307076143264312572426986480091780938261096583770582,315254232085284384550800151543024255190035486510842480869468552647692471783886402699185309469787300883627584836973055]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2864114241810682624682474224937843075803015741944972157259393541003904856523245870423067532230643645910861531968215242705179817786594671733047328753193134409514863710737052290481201696005808545047407242098285725700671550057270773478470558690792224278422079920794374113785985039852737578625714223432996967534194938265832569804909931614705193311762980525798810020532357336053651966174315057072642602846725417408627858604161857015547454882998465377713234350082171980711849482525865655280046891124481854721990917882405115886633008792013221315106781565587483173301053512978281464354074075183682562571376986199687812973457432753148769260264273678714810811890223325043061388519945806170118960831875897086044840626869888818482070602102711659372639373285075440118386817965882129129077877542315028750639568366424323777526396310117276664719213821751628972934331808827117431204406766867045134547946643844181916022888550012282680843542440927017902617693072011351971063867056906362841129177831562534748083758328989635545301930355502252531845223574641025581599739843153223075051054696408507357637770037841302162385522276465100422453090286880884117643484942489190214132016471185555599210808307718262530310678596248712951865546349356846254613928381635351469763915531602924769661500775171548293378649127754439279371844447736668619372052348267835162967950395522034825166256801916619413189642003883787453025929381783614495675315376729839065177114591189544213658428917661520414376085107840734620910869033381167899467786238865656357763044821570342028902147381506424277822812358038123000338627723208544966590770697878680863820612260680987981948281459833303907581768049735399372263779409367748443926017143154694468364687721275127130387906183897318671981004772062322351240973104348717773753625955577647675284583027862729507840341274803231932328321483197637184550765543181037974012147079142484694441092912114859159174699545528013777721436089886739126710692912419761347351152693576474816664168913533827711665330836351737791715260192297475701891840574965413934238555042217270164429796460547250989178866588721027148960015079023214977723044306558459850774332470925833129214734136399119801251127447975981200209508532497350940021676928394977142518811137012225861956608791503949396718640552223455178712518140346326266039913065543843156849373878809449093180332396187318137368238054686013740371201355108952759103620362890520422024224839020297961673623239023330859620500490275045746222877929638936169756388060238597524784676106551869916017457153526880807365330988822990169674851787314417186057421452898174906821194585888404067746136568258689640240683966243181884032099038508169989027775660530427559287187903230027180695974581008163333856640052535651772739559252468665570151406735850320906511797780195213290548925762594217821908591869979161500537081090511007094654648647811752437820426882231160486018536849645627201472242150558536930806490348852979359173205701317490572804768052291437560440268895663286865122927164699734320)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341702677311637748777038473358052846847804254588225180001596491093636426486941594524]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 413 s17 12800 (Replay.Compact.unpack 413 12800 921692873920588951759315527839053658998074715478521396268007652465019593539849450451227150560418270651334754542241869058158371956522636831930705967045026167868623820664737802977930140129660309983235159912366937905211110476962234087401996914880701770250196465231919800960192381413059773932385932311611890607268191033439526864075246795648652564232424686616748959020490936708948705859558051292395764135021765896423026632114739922280797532404944948258329804623676596400078707577622455285497669894222048677557391348561935049765603995583712139338547259732992833357786159528233116214796567421635543353975427184001311533715881708046627744575214383335527407293209418053897156446865127153377329884860846742444903171751650438391723272483827971625439205324382291537871963408113804398003253998580501290112451378548200972766682792121780168395613869638465241346817882807536990438684227698711759808302006877911940875514467590301253298242755970268336959061037990921510966401050733119226711718521265502587086665761779267671717952121243112648726048360595075245358901243419820838772279266377384256866154383524407045418679248728384269724367723583912734365414369812675737166671578335773083621030787186921431301502278355453501513961587008054088802373043719418940836904812176096462854630962383317231941678014750990435176239720258263133849859852783025170517006910327963850548720601832255174689494590837427484578316136001042697251042676073766855335926344315911951128717462748562448615847328211259031124487930145417929013773820959022858437795162217000566487946101343553284419978450701990848032932172319264193960515367886372551067618031127153066281407436725458040465335354920672311664482619777559080638605899438736570817505096743596255016557563210789522918155275327961381250132970830746774021179433077682222865228362095578282755609824080969837230425472742455769306364990998025937629822567751482449836378397891273234481012202527036594643693918331298110479429714449201774596211088410640294053209401819896032588009477219752798860292554021295618479427580895923849505027906142619981749911098743165398877239480903812113461925600009050435946209928413911123820367959686222739050432537922111931184228673852308948496419943987332940)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151064761179411144657737749429270267017427369205737832600222654630461448 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13212
  rw [show get s18 13212 = 33471151064761179411144657737749429270267017427369205737832600222654630461448 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151064761179411144657737749429270267017427369205737832600222654630461448)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b54 : f 54 = false)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151064761179411144657737749429270267017427369205737832600222654630461448 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151064761179411144657737749429270267017427369205737832600222654630461448 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=77 ∨ z.val=99 ∨ z.val=108 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b38,b49,b54,b56,b61,b63,b65,b76,b77,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have b23 : total t p u 23 = true := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b54 : total t p u 54 = false := by
    have eq : total t p u 54 = true ↔ (∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 53 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 53 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b38 b49 b54 b56 b61 b63 b65 b76 b77 b86 b91 b112 b113 b124 b125 b127
