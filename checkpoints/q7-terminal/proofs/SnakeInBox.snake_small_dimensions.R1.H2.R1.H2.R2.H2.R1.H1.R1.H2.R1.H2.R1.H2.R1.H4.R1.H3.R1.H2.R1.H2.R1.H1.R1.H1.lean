import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 653673446877058986332691415044) (leaf 4227337))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (.fork (leaf 43433863553039) (leaf 668530540958528860065840054278)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 4292879)) (.fork (leaf 44531361898505) (leaf 44531361882121))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4260113)) (.fork (leaf 4309265) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)) (.fork (leaf 4227349) (leaf 4276501))) (.fork (.fork (leaf 4342037) (leaf 84114854322197)) (.fork (leaf 84118612418581) (.fork (leaf 84118612484121) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4342043) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4342045)) (.fork (leaf 34636831121435) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 34638307647527)) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 34637770711055) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 96211495673871) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 757673105447744466510940487698) (leaf 4276531))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 65425170161715))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767558489956262898957153517590)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4210999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 66524279136281) (leaf 66524816023605)) (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 70926620696633))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4260159) (leaf 35738356228129))))) (.fork (.fork (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54431396159491) (.fork (leaf 802244386511778662864833232900) (leaf 4342085))))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 53331750412305)) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))) (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4342101) (leaf 65427317907539)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440164439) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 68725987057749)) (.fork (leaf 68725718556701) (leaf 53332690001999))) (.fork (.fork (leaf 53332690001951) (leaf 53332555800609)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577492225609516479488393296)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 59930430972003))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 65427854876711)) (.fork (leaf 891386950115555052973120356392) (leaf 4227433))) (.fork (.fork (leaf 4276585) (leaf 67627415068771)) (.fork (leaf 68726792478765) (.fork (leaf 68726792429613) (leaf 906244044492249402425136169038))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4334095)) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (.fork (leaf 67627683438643) (leaf 66528306159701)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 66528305946681))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 4391289) (leaf 137997233135739))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 137997098901563) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (.fork (leaf 69827243729007) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (.fork (leaf 74225961426947) (leaf 76424984682499)) (.fork (leaf 107211310260227) (.fork (leaf 76425118900227) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 960700713901814876047806603268)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 119310501748873))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 79724190703633)) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 119311307055253) (.fork (leaf 134704470073493) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4456855) (.fork (leaf 88520954929301) (leaf 88520954912905)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101715631349897) (leaf 119309428072601)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 87421711769627) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 87421577519247) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 88521223381137) (leaf 106113677893785)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)) (.fork (leaf 4424097) (leaf 4489633))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4555177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 105015105872015))) (.fork (.fork (leaf 131403384938639) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064700371882249584611865968782)) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 102816619585587) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 100617327796375)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (leaf 106115288604825))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866551) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 141304358510783)) (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 118211393167559)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 119310502125765) (leaf 128106595147913))) (.fork (.fork (leaf 128107668906181) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4440525)) (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4587983) (leaf 114912858317001)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 120410953392339) (leaf 134705007239381)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4587989)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441649751) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 4522455) (.fork (leaf 119311441764553) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305))) (.fork (.fork (leaf 4538841) (leaf 122610379350171)) (.fork (leaf 138003542139035) (.fork (leaf 120410684874907) (leaf 138003407790235)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 140202699612375) (leaf 140202699612367))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699514015)) (.fork (leaf 4563499) (leaf 129208120270947))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 133606435217507) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 127008828350631))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 140203907735787) (leaf 132507192090831)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 134706483601589) (.fork (leaf 134705544077493) (leaf 1238016210762704572061983342708))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (leaf 4588021))) (.fork (.fork (leaf 140204310192311) (leaf 4497955)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857147) (leaf 140204578857083)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002353)) (.fork (leaf 141304358904001) (leaf 1267728283010415679234809266304))) (.fork (.fork (leaf 4489729) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 138000454344751)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 138003004481621) (leaf 9664815120))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 12080734260) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (.fork (leaf 92368640737296) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 131951059927056) (leaf 11275493416)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 12080930868))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13423108168)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 109962840309806)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 131953475846196) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 131953610063926) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 116561118134336) (leaf 131954281152576)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13691805772) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 131954818023496) (leaf 113263388508236)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2629643)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678347) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3793035) (leaf 4071563)) (.fork (leaf 33354285072) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3350675)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3481763))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3743907)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3842211) (leaf 4071587)) (.fork (leaf 18322096168) (leaf 19127402536))) (.fork (.fork (leaf 20335362088) (leaf 20738015272)) (.fork (leaf 21543321640) (.fork (leaf 22885498920) (leaf 23690805288))))) (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 26106724392) (leaf 26240942120))) (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 28925296680) (.fork (leaf 29327949864) (leaf 29462167592)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 13 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 25 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 1 1 (by decide)),(endpointC h 19 0 2 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 30938562600) (leaf 31072780328))) (.fork (.fork (leaf 31609651240) (leaf 33354481704)) (.fork (leaf 26912079918) (.fork (leaf 33354530862) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 25301516340)) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 30670225460) (leaf 33354580020)) (.fork (leaf 20335476790) (.fork (leaf 23690919990) (leaf 25301532726)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩,⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 42 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 22 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (leaf 33354596406))) (.fork (.fork (leaf 18322292800) (leaf 21543518272)) (.fork (leaf 23691001920) (.fork (leaf 25301614656) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 33354678336) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2891971)) (.fork (leaf 3088451) (.fork (leaf 3285187) (leaf 3350723)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344))))) (.fork (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 22885761096) (leaf 23691067464))) (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28522905672)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 41 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 29462429768) (leaf 30133518408))) (.fork (.fork (leaf 30938824776) (leaf 31073042504)) (.fork (leaf 33354743880) (.fork (leaf 18322391116) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 25301712972) (leaf 26912325708))) (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28925591628) (.fork (leaf 30133551180) (leaf 30670422092)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 38 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354776652) (leaf 21543632974)) (.fork (leaf 26912342094) (leaf 33354793038))) (.fork (.fork (leaf 18322456660) (leaf 21543682132)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 21543698518)) (.fork (leaf 26912407638) (leaf 33354858582))) (.fork (.fork (leaf 18322686064) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22886088816)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26107314288))) (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760))))) (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 30939152496))) (.fork (.fork (leaf 31476023408) (leaf 31610241136)) (.fork (leaf 33355071600) (.fork (leaf 34294595696) (leaf 46574649350)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 1 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 42 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 62 1 (by decide)),(missingC h 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 7586487) (leaf 46708883464)) (.fork (leaf 7881631) (leaf 64700539577))) (.fork (.fork (leaf 46843117578) (leaf 67116753595)) (.fork (leaf 67250987707) (.fork (leaf 46977351692) (leaf 69667201725))))) (.fork (.fork (.fork (leaf 69801435837) (leaf 8799247)) (.fork (leaf 8815633) (leaf 9094195))) (.fork (.fork (leaf 9110581) (leaf 47380054034)) (.fork (leaf 77050077891) (.fork (leaf 77184312003) (leaf 9700477)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),(missingC h 3 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide))⟩⟩,⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide)),⟨(missingC h 5 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide)),(missingC h 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9716863) (leaf 9995425)) (.fork (leaf 10011811) (leaf 10290373))) (.fork (.fork (leaf 10306759) (leaf 10585321)) (.fork (leaf 10601707) (.fork (leaf 10880269) (leaf 10896655))))) (.fork (.fork (.fork (leaf 48185458718) (leaf 91681596111)) (.fork (leaf 91815830223) (leaf 48319692832))) (.fork (.fork (leaf 94232044241) (leaf 94366278353)) (.fork (leaf 48453926946) (.fork (leaf 96782492371) (leaf 96916726483)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),(missingC h 15 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 7 (by decide))⟩,⟨(missingC h 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48588161060) (leaf 99332940501)) (.fork (leaf 99467174613) (leaf 48722395174))) (.fork (.fork (leaf 101883388631) (leaf 102017622743)) (.fork (leaf 48856629288) (.fork (leaf 104433836761) (leaf 104568070873))))) (.fork (.fork (.fork (leaf 48990863402) (leaf 106984284891)) (.fork (leaf 107118519003) (leaf 13354555))) (.fork (.fork (leaf 13370941) (leaf 13649503)) (.fork (leaf 13665889) (.fork (leaf 13944451) (leaf 13960837)))))) :=
  ⟨⟨⟨⟨(missingC h 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 9 (by decide)),(missingC h 18 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 9 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 10 (by decide))⟩,⟨(missingC h 19 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 11 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 12 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 11 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 12 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14239399) (leaf 14255785)) (.fork (leaf 14534347) (leaf 14550733))) (.fork (.fork (leaf 14829295) (leaf 14845681)) (.fork (leaf 15124243) (.fork (leaf 15140629) (leaf 50064736314))))) (.fork (.fork (.fork (leaf 126448231147) (leaf 126582465259)) (.fork (leaf 50198970428) (leaf 128998679277))) (.fork (.fork (leaf 129132913389) (leaf 16041859)) (.fork (leaf 16058245) (.fork (leaf 16336807) (leaf 16353193)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 12 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 12 (by decide) (by decide)),(missingC h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 12 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 13 (by decide))⟩,⟨(missingC h 29 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 13 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 14 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50601672770) (leaf 136381555443)) (.fork (leaf 136515789555) (leaf 16943089))) (.fork (.fork (leaf 16959475) (leaf 17238037)) (.fork (leaf 17254423) (.fork (leaf 17532985) (leaf 17549371))))) (.fork (.fork (.fork (leaf 17827933) (leaf 17844319)) (.fork (leaf 18122881) (leaf 18139267))) (.fork (.fork (leaf 18417829) (leaf 18434215)) (.fork (leaf 18712777) (.fork (leaf 18729163) (leaf 19007725)))))) :=
  ⟨⟨⟨⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 14 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 14 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 15 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 15 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19024111) (leaf 19302673)) (.fork (leaf 19319059) (leaf 19597621))) (.fork (.fork (leaf 19614007) (leaf 52078248024)) (.fork (leaf 19908955) (.fork (leaf 163094143753) (leaf 52212482138))))) (.fork (.fork (.fork (leaf 165644591883) (leaf 20515237)) (.fork (leaf 20810185) (leaf 21105133))) (.fork (.fork (leaf 21400081) (leaf 21695029)) (.fork (leaf 21989977) (.fork (leaf 22284925) (leaf 53286355050)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 15 (by decide) (by decide)),(missingC h 43 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide)),(missingC h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 16 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 16 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 185108538139) (leaf 22891207)) (.fork (leaf 53554823278) (leaf 23186155))) (.fork (.fork (leaf 190075200287) (leaf 23481103)) (.fork (leaf 23497489) (.fork (leaf 53823291506) (leaf 23792437))))) (.fork (.fork (.fork (leaf 194907628323) (leaf 24087385)) (.fork (leaf 24382333) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide) (by decide))⟩,⟨(missingC h 54 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 18 (by decide) (by decide)),⟨(missingC h 56 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 653673446877058986332691415044) (leaf 4227337))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (.fork (leaf 43433863553039) (leaf 668530540958528860065840054278)))))) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 4292879)) (.fork (leaf 44531361898505) (leaf 44531361882121))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4260113)) (.fork (leaf 4309265) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)) (.fork (leaf 4227349) (leaf 4276501))) (.fork (.fork (leaf 4342037) (leaf 84114854322197)) (.fork (leaf 84118612418581) (.fork (leaf 84118612484121) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4342043) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4342045)) (.fork (leaf 34636831121435) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 34638307647527)) (.fork (leaf 95111044505643) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 34637770711055) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 96211495673871) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 32439284441139)) (.fork (leaf 757673105447744466510940487698) (leaf 4276531))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 65425170161715))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767558489956262898957153517590)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 66524279136281) (leaf 66524816023605)) (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 70926620696633))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))))) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4260159) (leaf 35738356228129))))) (.fork (.fork (.fork (leaf 35738222010401) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54431396159491) (.fork (leaf 802244386511778662864833232900) (leaf 4342085))))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 53331750412305)) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))) (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4342101) (leaf 65427317907539)))))) (.fork (.fork (.fork (.fork (leaf 66528440164439) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 68725987057749)) (.fork (leaf 68725718556701) (leaf 53332690001999))) (.fork (.fork (leaf 53332690001951) (leaf 53332555800609)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577492225609516479488393296)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 59930430972003))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 65427854876711)) (.fork (leaf 891386950115555052973120356392) (leaf 4227433))) (.fork (.fork (leaf 4276585) (leaf 67627415068771)) (.fork (leaf 68726792478765) (.fork (leaf 68726792429613) (leaf 906244044492249402425136169038))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4334095)) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (.fork (leaf 67627683438643) (leaf 66528306159701)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 66528305946681))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 4391289) (leaf 137997233135739))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))))) (.fork (.fork (.fork (leaf 137997098901563) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (.fork (leaf 69827243729007) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (.fork (leaf 74225961426947) (leaf 76424984682499)) (.fork (leaf 107211310260227) (.fork (leaf 76425118900227) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 960700713901814876047806603268)))))) (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 119310501748873))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 79724190703633)) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 119311307055253) (.fork (leaf 134704470073493) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4456855) (.fork (leaf 88520954929301) (leaf 88520954912905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101715631349897) (leaf 119309428072601)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 87421711769627) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 87421577519247) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 88521223381137) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1030033819615609698666218127392)) (.fork (leaf 4424097) (leaf 4489633))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4555177))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489643) (leaf 4555179))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 105015105872015))) (.fork (.fork (leaf 131403384938639) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064700371882249584611865968782)) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 102816619585587) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 101716973658265) (leaf 106115288604825))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866551) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 141304358510783)) (.fork (leaf 106115557171361) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 118211393167559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 119310502125765) (leaf 128106595147913))) (.fork (.fork (leaf 128107668906181) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4440525)) (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4587983) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 120410953392339) (leaf 134705007239381)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4587989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441649751) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 4522455) (.fork (leaf 119311441764553) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305))) (.fork (.fork (leaf 4538841) (leaf 122610379350171)) (.fork (leaf 138003542139035) (.fork (leaf 120410684874907) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 140202699612375) (leaf 140202699612367))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699514015)) (.fork (leaf 4563499) (leaf 129208120270947))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 133606435217507) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 127008828350631))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 140203907735787) (leaf 132507192090831))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 134706483601589) (.fork (leaf 134705544077493) (leaf 1238016210762704572061983342708))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (leaf 4588021))) (.fork (.fork (leaf 140204310192311) (leaf 4497955)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857147) (leaf 140204578857083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002353)) (.fork (leaf 141304358904001) (leaf 1267728283010415679234809266304))) (.fork (.fork (leaf 4489729) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 138000454344751)))))) (.fork (.fork (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 138003004481621) (leaf 9664815120))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 12080734260) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (.fork (leaf 92368640737296) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 131951059927056) (leaf 11275493416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 12080930868))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 131953475846196) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 131953610063926) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 116561118134336) (leaf 131954281152576)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13691805772) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 131954818023496) (leaf 113263388508236)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2629643)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678347) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3793035) (leaf 4071563)) (.fork (leaf 33354285072) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3350675)))))) (.fork (.fork (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3481763))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3743907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3842211) (leaf 4071587)) (.fork (leaf 18322096168) (leaf 19127402536))) (.fork (.fork (leaf 20335362088) (leaf 20738015272)) (.fork (leaf 21543321640) (.fork (leaf 22885498920) (leaf 23690805288))))) (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 26106724392) (leaf 26240942120))) (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 28925296680) (.fork (leaf 29327949864) (leaf 29462167592)))))) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 30938562600) (leaf 31072780328))) (.fork (.fork (leaf 31609651240) (leaf 33354481704)) (.fork (leaf 26912079918) (.fork (leaf 33354530862) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 25301516340)) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 30670225460) (leaf 33354580020)) (.fork (leaf 20335476790) (.fork (leaf 23690919990) (leaf 25301532726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (leaf 33354596406))) (.fork (.fork (leaf 18322292800) (leaf 21543518272)) (.fork (leaf 23691001920) (.fork (leaf 25301614656) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 33354678336) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2891971)) (.fork (leaf 3088451) (.fork (leaf 3285187) (leaf 3350723)))))) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3678403))) (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344))))) (.fork (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 22885761096) (leaf 23691067464))) (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28522905672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 29462429768) (leaf 30133518408))) (.fork (.fork (leaf 30938824776) (leaf 31073042504)) (.fork (leaf 33354743880) (.fork (leaf 18322391116) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 25301712972) (leaf 26912325708))) (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28925591628) (.fork (leaf 30133551180) (leaf 30670422092)))))) (.fork (.fork (.fork (.fork (leaf 33354776652) (leaf 21543632974)) (.fork (leaf 26912342094) (leaf 33354793038))) (.fork (.fork (leaf 18322456660) (leaf 21543682132)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 21543698518)) (.fork (leaf 26912407638) (leaf 33354858582))) (.fork (.fork (leaf 18322686064) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22886088816))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26107314288))) (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760))))) (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 30939152496))) (.fork (.fork (leaf 31476023408) (leaf 31610241136)) (.fork (leaf 33355071600) (.fork (leaf 34294595696) (leaf 46574649350)))))) (.fork (.fork (.fork (.fork (leaf 7586487) (leaf 46708883464)) (.fork (leaf 7881631) (leaf 64700539577))) (.fork (.fork (leaf 46843117578) (leaf 67116753595)) (.fork (leaf 67250987707) (.fork (leaf 46977351692) (leaf 69667201725))))) (.fork (.fork (.fork (leaf 69801435837) (leaf 8799247)) (.fork (leaf 8815633) (leaf 9094195))) (.fork (.fork (leaf 9110581) (leaf 47380054034)) (.fork (leaf 77050077891) (.fork (leaf 77184312003) (leaf 9700477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9716863) (leaf 9995425)) (.fork (leaf 10011811) (leaf 10290373))) (.fork (.fork (leaf 10306759) (leaf 10585321)) (.fork (leaf 10601707) (.fork (leaf 10880269) (leaf 10896655))))) (.fork (.fork (.fork (leaf 48185458718) (leaf 91681596111)) (.fork (leaf 91815830223) (leaf 48319692832))) (.fork (.fork (leaf 94232044241) (leaf 94366278353)) (.fork (leaf 48453926946) (.fork (leaf 96782492371) (leaf 96916726483)))))) (.fork (.fork (.fork (.fork (leaf 48588161060) (leaf 99332940501)) (.fork (leaf 99467174613) (leaf 48722395174))) (.fork (.fork (leaf 101883388631) (leaf 102017622743)) (.fork (leaf 48856629288) (.fork (leaf 104433836761) (leaf 104568070873))))) (.fork (.fork (.fork (leaf 48990863402) (leaf 106984284891)) (.fork (leaf 107118519003) (leaf 13354555))) (.fork (.fork (leaf 13370941) (leaf 13649503)) (.fork (leaf 13665889) (.fork (leaf 13944451) (leaf 13960837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14239399) (leaf 14255785)) (.fork (leaf 14534347) (leaf 14550733))) (.fork (.fork (leaf 14829295) (leaf 14845681)) (.fork (leaf 15124243) (.fork (leaf 15140629) (leaf 50064736314))))) (.fork (.fork (.fork (leaf 126448231147) (leaf 126582465259)) (.fork (leaf 50198970428) (leaf 128998679277))) (.fork (.fork (leaf 129132913389) (leaf 16041859)) (.fork (leaf 16058245) (.fork (leaf 16336807) (leaf 16353193)))))) (.fork (.fork (.fork (.fork (leaf 50601672770) (leaf 136381555443)) (.fork (leaf 136515789555) (leaf 16943089))) (.fork (.fork (leaf 16959475) (leaf 17238037)) (.fork (leaf 17254423) (.fork (leaf 17532985) (leaf 17549371))))) (.fork (.fork (.fork (leaf 17827933) (leaf 17844319)) (.fork (leaf 18122881) (leaf 18139267))) (.fork (.fork (leaf 18417829) (leaf 18434215)) (.fork (leaf 18712777) (.fork (leaf 18729163) (leaf 19007725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19024111) (leaf 19302673)) (.fork (leaf 19319059) (leaf 19597621))) (.fork (.fork (leaf 19614007) (leaf 52078248024)) (.fork (leaf 19908955) (.fork (leaf 163094143753) (leaf 52212482138))))) (.fork (.fork (.fork (leaf 165644591883) (leaf 20515237)) (.fork (leaf 20810185) (leaf 21105133))) (.fork (.fork (leaf 21400081) (leaf 21695029)) (.fork (leaf 21989977) (.fork (leaf 22284925) (leaf 53286355050)))))) (.fork (.fork (.fork (.fork (leaf 185108538139) (leaf 22891207)) (.fork (leaf 53554823278) (leaf 23186155))) (.fork (.fork (leaf 190075200287) (leaf 23481103)) (.fork (leaf 23497489) (.fork (leaf 53823291506) (leaf 23792437))))) (.fork (.fork (.fork (leaf 194907628323) (leaf 24087385)) (.fork (leaf 24382333) (leaf 24677281))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740809,31584645172782617628683,43893531317140859200334999466348557,249914984625692740376979467474434691090,43974660955555465882030788471492643,750303285284,769630769189,204715715923834479875035254791665913896,2795589178279578608743152335584827031729545696354209435692,42512821916204311943080085215842350,252573765106100831984798803976665862195,65041907921175605201674990179909239969990794612791,180786690887057399296261375476134842425,4536095224758256227553485590586,180786690887057399296261375476134973506,2308629783299049774904388932634775343337550,204715716399240931661029344854877540508,43567269502090665129625028923592862,252573765581478272060221599536183152800,3169205089899514502266808701095,281811994949073091083036218040371122344,34400878286054996355003299541553323,140940972205,290170533230531739405815984,281815159004971260743622292214492958898,271179793743935201530920368754601496756,35569088025425112076470,111951057080,42269670743487100654289191162679483,139865002174,1110809266122141208188925383613398928855233,3347527697054309484932488564931,146312696004,281811264772426257750606996552715342022,285803329829589708031888176537700602058,249914984625687904231177344765005566156,1484759985806680735895459857299617038740705919328587983,30507200271690417960916900147597521,28337441763843861024979,212692057929625910616795628322530791637,329668097554835392535778668967513034966,39674790119581311752153971198857440,212692057483959033993285395959386706145,3169281252668872079474821173476,25962752021863400093065534578921703,25962752094399687139706233443356904,249914984595977343288003923809345999082,265862232723678548598829126245079847169,34401264525765547754731697400451411,43162096766047774152942870219264343,24989711368122979023220606944547183,43242750948432238402841872903016818,271179793743935201531046476141237637516,30830530399284353119650688324735373,3208861485626584720714412200334,3149471794041146863022618120591,201928716463163000658500170576219544666360596866448000854369440846890524544043184609235344,9517280826986865108977883856404808627817274169393346681747561912013201,24892335132910418416612229694425932156749490499938329964424848598226064535948541301138,23435333463741121289881879489642060134464009010932815822978943747673565530598585667987,25962722349988821341376621411570070,265862395022569459364472591800288678296,265862475835286759219624245176182509978,265862232723678548598829143839681810844,32454242362093741088905258800255391,4575694797429831507103958143394,25962752089563983969351706162401701,289791500535351403257753963260164870567,25962752089568706389893164498194857,69726894788264498763776451440028006937904198650935211603800045382347179784074085710368310135264383403,295158765710817470798294007634095731709623495717767504764019470197057510230798903076659448612324115894276013130508591975397331375,271179956122054270383555546618413191600,148459852209,212692057414605377573507233281307840946,25962682735907564155164629111148979,37321971159045143031472553543995829,297767761025218770251015761027040022968,2221506200552036980309000792616955120718265,8511583827505278840104808838090783770227277323423309481178116217950130292721458799845593614389691,149533594044,36348603640774365979220955191316926,25962752089563983807211123655053760,904032306555553959086944797447808493758212629883982275,281815158995077412869076037362729095620,42594189297145527381072347183256006,281815565128544398711162796566763540936,35374632025900666463176820036080074,1377018814961397306686435673510585542567921425727230413,4575714140242945341170752360910,249914984625687903935524994637622907344,329669314529129430118844100839923421650,33816470356572361012607754054230239291834370557117686389668316312215835304663918580179,44542568424457712653901311507501525,329669314667782341886975683652945973719,212692057454248473050364196373801210329,41945152189828673927506035142103514,2733473160643470340087429075419,30830530399281991810323858977591774,30830976061325863755319075577106913,30830976061325863755319076650914276,2693952182760441666778899550695,329668097554835392831448998308226798057,1137509385371621685994188157317080332076561649256305131,40242826342711010456606833787802093,34400779250852148744550678072136175,200727545010060170946699873308924908016,33330803133515928744877888577524359565173768847354651509355363209781109233362616455668,305741993383089884747231710163694391798,30830530399284353119650679734309368,3941850149484205748954369036793,1383005856507937219655295756560047774142849795557298684,904031575804392245143645056591249485087655456158093823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 170391440286301401873226207922165479776675743884866753797841476367980737281350615650865842562767837663204404811292743597489680895687980482319853912801365004417039510148938526900764475926240567639168790031972200875321899438179965157762222054623989957630985885622612131917684345911133583904138755563439846072933997528726012263748846549081058211308344532350233858321228281079572941791187201235810162704482189011698894083936396342164083055402587188260594006897782859714014483835559345573609527190484887973755579760667879556479639904798637896185257522320045335135984898840399369493095202461878541551302116188332439037152990744481666313540854590375705840175191689279024675413463659519990313179693394184272207542547645869397317371566936135053447633617199495436593477486858782098106748485267275892036154840535360474598406288305913341030518877176394100052161922300496204768089515776177038575948667701724047134152939460244882931340222836280421625719612692799812846180976386457474789998928877061187191267953142102610640098814752186751400185470148678761836699144598581658830677499696192532531643145862001605878128787454404667244691090067552533564220220301352076449911525600867288605756137885552593485987748923542314181671348831407658499170968818706358839446017717408223847041020256419505453684469918453652066056390916510617403946688825706550276268584606340591971640628090865917440838965707012875824343111081189932915026746154457325773106771104324226868989273475171872094735803047520694121757646611866836801217159258292204977039060306780968425524574259320125537667427400793611023495852694391851502063642054388240148120794913888522934095017753963165682919003056882010418142060816786413368738609181842407951150928409545680600725706099613706579869198048248088728254131532957879453622542149944648972493623778869393446246105426097574650193112379919622325349422086161838777953670193713407355083626921061079135917327259502918766598584194564543615946610178290826077519503687949676193729967422939801137723820335548926842687296900725015096771446802704777048608761343176586867272969918981969389631772699554334362533412473465949195299714844294598682428282509178263946681207350610767849536794266041100233874702989423718356032541689246406130635636352135878542687245593897285199110583937144532140991275148841989797415442060754370724348850396594004156923999637169783965941900540330540230888148942756565097161638940212018026378035672586350677866844783406305031015898707045086604428387707157406395107487398596750386014523815158117571617061833507682472917082848171408511397014544032734676848370115811561346978009318214170206554841104309416500100175936884154591983538606679087214511539781988371107998888518543349036225531833307741417724557033484711883976995466784212854442095543554213565036995707803503850406892057534154118779540233970356165845488730906587099014102360015775287294322713195333813495528924008598166894714096577863641301275349786845678161678975385629940269047855071767401983543502371723491998985362053858656813238722202859710800416129600500017160807387385114868196722443375382491185188953812752532328955543788168348088096515164016856979932358570266240573329627220240492632989008252034796350269090080097057037447289139635032961334854719822640424492162494730042785930294561588472598487960780279043856919810771664845362627556020504716535364428579903193550908559219009690427454141612662135591441321486025955859352129534)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265862475864968302991017218532130722305,24502874146735860711267074377716226,200734117808355358642840545602935656964,249914984625692740376979467476850610696,25962752089563983933327306921513482,33087969521987712934553709613837652544147144352189543569705932201812066989158014652945,34401264537855543892709526683783701,2115496342393372,297997406752,298534343201,346857443876,347394380325,456930595373,457467531822,476260307503,476797243952,495590019633,496126956082,535323316789,535860253238,575056613945,584184533562,603514245691,604051182140,623380894269,632508813886,652375462464,701235499586,720566391363,759762752069,33270094730633875034952409167602357441644869993350681649823289615225089265896002949711,45110396607160740651623352146137683,45110475893359959425771834543510100,45434994447018386152554990564086357,6225499801588310,6067169053315671,142263740549316615541336,49689615529409843801,138791326298,138792243803,41944676733798531495709248820712028,139867361886,145238495839,145236660832,145238757985,32845135910459496477148023100818479838513167137591616629042410107346383162061314331234,32845135910459496800688776875484712680816843497308026129549455650594703953507363590755,146312434278,146312958567,33087969521987712611012955839171419701843467992473134069198886658563746197711965393512,44218049870799285927118155486925417,1255007116998648201488962156,1257425263785782639191200365,43780171533839503982,45113399751799018095,140937695856,140940448369,142011306610,143087669875,143085179508,143086752374,143087276663,43242988661935772078342186262139512,144160363129,147384472186,147385389691,147384996476,147386045053,147386569342,147387486847,147387093633,148457951874,148461097603,148459786884,33573636745044144878742821315877299428504069702236168949511839760998472269013267518085,149531955846,149531693703,149534053000,149531628170,150607008395,150606221964,150605369998,34059303968100577146472686792583179155164671411999203829824792863433198340314569642639,34059303968100577470013440567249411997468347771715613330331838406681519131760618902160,130761659463627525258831413009387496455073037164710760713608029938641343121,130982542306671490450669119863995448289182146288964635623945711817413169810,1835362346379344792857481877,1837780493166479230559720086,37258163221082215063,37294196416147690136,43243642335384419916664407853503129,111667808780722022333015724340992676506,43811946032154885476094455557788315,44217594224227918884573400583508636,44542112777886345611356556604084893,45191149885203199064922868645237406,45515668438861625791706024665813663,130277974990531682693623483478663369376,159523262527675440884594720916302336673,131607203006126057341880513773078516386,44461220852975272587126889360790179,43812342201985809133755960339600036,44217990394058842542234905365320357,24610590908272808615,24646544938501083816,1743472768396169768967606955,1745890915183304206669845164,1970773253868646467036779183,1973191400655780904739017392,2323827997776866360336126643,2326246144564000798038364852,25963197756440607443559670334100149,24649501521382202228820821603542424886030346297173828229293144634630190984380271563446,26286993318058866233089087030530743,30830976061325863755319075576124089,37322020676646271670718814619046586,32291636424574613711617968346075835,3169281252668908119266956415676,3169281252668872081673844429501,3169281252668908119269103899326,2733434475017242671953838478016,4437086614293784211702045217473,4437010451524426632295009489602,4437086614293820249297304687299,30830500683885788332523516058833604,5070913132041662716939237069509,4952064843050818288247934423750,3763492480381300689683561190087,3941811461496542637806823084745,4674761435005335321266385851082,4714380351965818014969986159307,5051104882929962842485103203020,3565402728330794740662689600206,4575714142308998702820921643727,4575714142308998702819847901904,4952064843050818288247933375186,4120135278462438794664872514259,4833217762395335503453115126484,4833217761362263787724288037590,4437086614293820240499064181463,4437086614293820249297305211608,4437086614293820249295157203673,3149471793893482829642153792219,4496476307207549781085215986396,4496476307207441694694159094493,30507200271690417942902501370663647,3169272794910591342927906902752,36348603640773628055414814773613281,4437085405367964597072870511330,25962722379003041012127721604518627,329669314667782341886975677055876207333,30507200268063640538086415674381030,135596834243425440452749669618531963623,8511583827504550339259368681323190578490342398666057470983362908188251226333616373552712664945384,168823957093254055133703095283208956804547094123241,35374939035030261663501614721929971,5110351897358949323736796631798,5085179761724107796910724348890431644473823991,5620457541502900817219817707998975871757128443,99640556391156837014599531520711254150948549623780150090404604,24710209924264255992672776365994994416948088499060782383800445641564721467764503745277,34238985495089327314007140776121090,30830976061325863755319075576910596,252563705030931376126233574522846286598,269067353378484195914075293625815705588604690205177776882778758995884834955495587020280584,249914984625687902164655577960015368969,305740289611161948329642283204863234829,303081428020921273522829946884962128654,33270094733350402477907620503485545217688889655648497560733156466115150649684378522384,2814898823222011153470953464510555282019089,305740289611161949215212099532488086291,25962752094399687247816819930993430,25962752094407951443202838046872343,2700651025758472939899007879572004011414296,2700651025758472939898860197533023278109465,25962752094399687139712835882324765,233962301564917945138891016528707687198,281815159004980933183323050757386933024,3211666673355196804509224523548354820213674786,297767761025218769217853953518480036643,27867046874131066056457655739249445482545675972236918606341686350638761722669016814373,22068687921332918247471179847045926,265862475865002155865607695309296112423,36997412994932088985341109347816233,32453885830526723783090145503744811,37159860451945310204367207345001262,233962301564951795799709984695933473585,8511583830489582657212790624489799551244034712207157354861290845830050604115207460447091929912115,281815159004974888111430989679873495860,265862476172013705378482625205320028985,751327671079381300143742187551609514912241527158018875,36348613619248819002193903611188029,281815159173344405303593612030386639678,36348613619248819020188510105637697,7405832655303098032860191660972618321080153553078332101443,7405832655303098032860191661111268814701209764465127920452,4575714142308980684023291908934,305741587804222453913786439643521487687,168821191800840131848027118312841203506587338117962,285803329839493228493781202322612228939,2482843722555726864727908406820889285628748,249914984625692740376979487273428685647,212690516020829156466243086382749717328,249914984625687904230690914215485150033,233962301564917944548577176378059789138,233962301564946960096413500785340453715,45191318289781158529746954191278933,36997412993724048717548217946084183,249914984625687903935543013434178900824,30507200271690417438457553072329562,25962752021863252519134941309997916,329669314529129426429441249515931177822,60668581354713412464058773615837054792357243689706388518900577,3049099504547007381474554782094345973371746,5716005690453829319751669583890992020991286702870328944601574228398951,329669314667782341886561350289278374760,116932263533857540553692416912386727294233739727725,204715715527663444600999124053932512111,33330803133515928744877889983766793784158755579261033679130577336671487190833858614130,5348205652079932715718337762163,1039011697693515481601980153283792820150954092091811059481513403583286146161274898396570981236,1039013688443507280317792145140532419550546879948823990735058915520087427344641598706643374965,273045939269762488278147521116307179935920852100676765748616838141692959554217846200603512,32846217878076360514840157969082911127243108736122235991277492911464959353633511838585,33330803133515928744877888577524359567731575145867909214872021029850754299194003166075,8511583832479057802178376748577001308336795034679963344064316113299960690217538138706787557446524,19148843016445345784024781799428993,271177440806128794813758718816857887618,265862476172049973448723401007897777027,291120891097433160043116039172976743300,289791500535351403848500148974770361222,289791500574969112473386983034631885704,34239015205649089571513020943799178,289791500535351403996074101564446774156,449627133960263714263346218657736313527037544694170740715055933704536054829967,34238985495088146722386423364817808,36348603640774365979214356245156754,36348613544294975266037752501408659,2308629782487614741473922008970908514128789,312389269503781738784198393634795230103,285803329829580036330057194135986017177,303083537579696609788990885333387449242,36347989618887069809970807240135580,1229735796255611842712681717598731376510578705222502289529393704412013125935828078194182039255519709107104,34059303968100577240867057933025620111864603072289043888515951183495382050175186113442,1229735796255611842712256588332601640946875409433943772790091918973755188184804669181231472132852779586468,204715715923878005484186006542571312037,303083537411327093925120062428417364904,200727545634048443732645679314963469226,36348613544293647100473241506714540,571203542524765944695535001886958182027733264184253588151894805291127986360056333967839051120702680994734,303083537579696611560004540344373089199,281815159173355285635898075109173498801,281811264772427466086040704641112740787,281815889340088927395115333149443494838,63734730818850226656692389760636173220895558414126927537003476995532310395729915901394271719631718074453551485883,10794834846150292915268020629002363708123714492,249914984625692740376979467473628468158,34400957516636542958292661924271039,36348613544293647100473243922863041,163707095801495743951940147488657074507309240292293,41965017434389698994899431035885241410077246356048445281603365106438443977,291121621264178891503251327662302106571,37484250253795317373506791047140300,11240925983341441521007394059237973753093755854,271175493397689143943090824959410082768,249914984625692740376979465274605212625,33512928342162091168828863049498681563714032982650386290152635634888370923701756236755,30507200271690417996945697166496725,181246185890695916327758966363132915085447773197272,289791500624483086086589599843102626778,22068856289649154070303106226590686,4437085412451604391172205089759,329669314667782341886993695853505942497,252563705030939839788697532302248219618,25962752089563983933305310782460899,1287211732447319390403899406894977692659990164380324839,329669314529129430709572300759698510824,329669314667782341887047811617607128041,305741506674584039602324779197553578987,2700651025758472939898860269590617316037612,329669314667782337606862684192157209581,180789044280397931634582743388680098799,372202663164052316589805480618274984945,2047303554053635309039967933707229289092082,112497825749082582939114514309575551379641922108550738769089526,37321971167507476194809173950993400,34059303968100577146472688198825613374149658143905585999600006990323576297785811801082,348267877318712142683245419468543038460,272548616033352704286424525338437669413035215233749570020939409031652845633127221053101054,305741993452414526947104919165646279679]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 328397443323880316978356004511698127639410249485233547791182580545536683759729672323754471760386470638442090672834107055762686696031406187873523945817997091221671564448397999315957307627857002087583045994619377287726744367650740363373617123889397751045003575017773417420323340589327500690038565677861523345970324137231798035654672024358659614025539036448562500105712886166147352452596872546539117578244080745555551591811591849784806072803027148536799020117131687165739024145825879908210534336078592547848234217853044552178581257254084003969747436866476478364258518797535239395505206955037354372017590959425345836386438555005598732891793399316969554225875530456184110703929544464959136467666172225923849302787460244241459619391225965984596032212497262752072986339934001590463026270446280730887738734602427424397785521973575522709235787377522530458362328088690818521190753908925652019445668347412846441755022176800392127592591774484036934296678931838929420458964539562754144326876389883077595212599777467446550647410499265831115635761721087295593986570662861462440261326831586774808359467559285233131004730664922271587121997183074878346310649123535040280644838296651388927605669013726480872433425319443509414428999310406149664491477951559430273794341223989769705003812966174765412686982896704214626452719583621985680279161437263375428963769614820318480423147751884280297323985201705384420234948059828984245707901528354225869097511192223659843282664749178492700159153547714989777618712105315600242063787674096246936282554227440140309982847695796342024317728032943054562008823302164830834125173561316109225701254991189162846964883570022054775321184808729972496200019535844266916558881515824139366020524144634393282333686962536654468285923465647847682222833631899881126105719062455706745173602192334001507449417656385457454429452395150020335807698800150326616227918480543917155172454327113795697332802788042109763168036666252965019902624734707217225890166771277676204691037878328424696193892834582093895436809797754871376287907772770666470047798021559931965057986744449236297240214509874779842913276683554793880268987025551436583559629643995397870853682381036213765963095095879269987274486767985879351519621401434333092037000193705616968903279260831622236690435579065897694912417408073464152568168904030717461615255034673144577391683334004891211457463076346912459173495084293996851006600990267146500605951843051935071971947777265604551923071892980994618996050630474812731980007459609718300958603136738097757781643940555258904900604682155650270168768730198377711847016049053356721845591369925055212998701717258464407016601641342488313086480547726859873572730142899835986191898957732261166094504588217603783537129016286907073510433731440320783279926953539059152642455451077922953631907273712442380510378186979382145988647985558069931462802390636354931666472180579072040536019497370440712637588874335958612141307507954002132321490971828942594322746920487805598245839556712798233755397547402659496218233172550280361153958061969448997902367598217640010125789255283677412045996221270327846411672281190028481049461416059679012400126963715539416675539659645847821996825487189761674294670375545923368081843017282145442650842469347886444563949814497625486668338569875347092025229840555178965244341734534226100519188814711784977495093067711497598536542565632975453375150037817891730187670555862812695467109463642928577528150021130148741273446901934728987712075084998716681827458912148224871102633342662088976862334688217443227414362647331289288954276674762601504396169333875670734502996659612141362517562588005322530527640151779956258492628398651894999000909933380883229402840003364599106659463654054804812758673405703636190248964641822990447746304478634567337965952023287695083551851753934933410749362519285959850710976018273253881269217590210330076177846515241877787469961374260399734910028072153421916434385391382794398578788859441700333479485568905476285325974041758017803220466541941134850067301172073925812713489153846437789374022195455289831022889602027653922895940986727617406597711482933486174221018941902832623258181665084416817997675148822161821346126930061822161012302737796017139822923509856188547717184903819341412681964328853186573002910360506747287446046431512623927252265452976647172572823454161560790135072778872808373191370735103096021160334222386171827102086793792586)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [305741993452420571576293064305409397762,69726994937099249858080538420313742355006884067795464807887256939473237673694805241587915831926592516,180786690570106061398862620982075692038,40242836246227044608562604036068362,2693930422095688636439908979725,47597880608797918308033898757783122877757704304029699195340394586621350932,2308629783948037364619671061099467362276373,312388539099347892855931011531362997270,271179956003212031039719917882912281625,22068687851210498055109441380160541,1137511577891686624730932940520992638815472457087587358,40242836246231619959596413208761386,8511583827505036006489662119168252706181021488902465483809228931879365338528961964924237002314797,36348613544294975410161736666747951,4437086614293820249295156974675,289791500822568000662839593871653606484,281812643986184034713948628240204829788,291121621264178891503251301274023040102,281815158975264327168581900466495165567,40242836246230291289558373325345981,3169272790188170816862733472959,329668097535028352350492895297073059008,271179956122054274515680266722927711437,285803329681024812730722144474942051544,271180036964461581656105927390750479578,1287211732447319389738636352083324209726735972291581147,281811021314183953288591506791925552350,281811021314183953288591506789509633247,34401264523347253393620483181909217,25962722379007763540757770020623587,2308629783948027463517798767140080752792834,2232718262545225353513285297350679543643111124753796699201535591087945855845805280696336651524,249914984625687902164655577962431288584,10691910169163352806344408622477431478374183553507003208970,30830530399281401352353118770599180,25962722349988821341376621411341581,34888101777375073651259213396514062,265862394705648344612942549387177366802,281811183622980802515359192178484319507,33103002145452433817909320525550938,271180036974392908297564157524103140713,33103021987555305858152680596968811,271179956003212031039557772898600752496,372204529363633854591404245344308794745,230707273534201530235024730556447497240293991060114147615741633921391942440316,249914984556357215335738345605862004093,28559851265248772599962280142050687,249914984556357215335738343404422796673,305741587804222453913786512211288921474,36997412994931793837440328041502084,15353445833872661577018502614039007121195718964436951333686345859097198993833882697168959206331781,4536115777825355249546074101126,54886124751008753667565000948838305372503102762832490269558878661541893511,27422946905149826026989546490664328,32291319492581300620417374741435785,36835133924361464179372770690438538,36835133924361464071286379633546635,4437010451524300507314308257165,3169277634155644652601455580558,4437086614293658086721343985039,30507200268063640285865039963526544,5278687557543279717963870377361,5427395123654208079483262866834,5397655544949697129464526443923,5348137943378281918468561474964,5556111869978225804651614344597,5516497788721093635854842369430,5437269626206829298261298419096,1039011698300666235617477630441528480021581425131653046047187000778800581738363570123273672089,281815159173355285193176217340144260506,36997502125405991713046903845557659,34400779244806634040597222914266525,36348613544294975211994556972963230,2693952182761000181303219721631,281815889340101016653311479441190557089,25962752094399687139728229582411170,30507200268063640285884827950683555,34400957528725801118401359754040740,13630690450064289276280745505461669,16065332398208747234116273653945766,15903073118961387047561460385584551,19473054507772880967357754018108840,8511583830489764856535611677112886291308223801407283213580471295170029226173585956194199549515177,204715715923878000761675388690687989162,150108592572065677539096647824445091925674724478884574317055210358606422508800415930095720131458241964,904032306555553959089378864881746533872071292051985838,904032306555553959089378864863612351303845885512193455,87588128273402520507124119655136813270384987553759181552391601,48260448258089812431627635320561717321193010765358056304635996912106083762,55635704398676391728563,45110396607160740651623356712457652,5546251880586926886283386459573,10794834846150292915268020629002363706244437430,1229735796255611842712681739857951280990284209850359215316514834213247589137465454384786731648304882652599,1676260545301552901382665167231589933876855180138911160,41965017434389698994899431035885241410077246356043609283158967218520298937,44542112798440445962242664922518970,30173966183650996684091948375042615600001310641135932240884748550734780784324022638015,388070205934956382462776772,33103021952493062383989320865027526,1211817838318189409027797050088054086816266996108357401183117432757810946557361661300464352631303710184906,44542201954304300019425623144568267,249914984595977341221968587545823057357,200727545010089186199406317931283912142,271180036964461581656322210144965105104,2308595886605814757216916190020372488525265,40242826342706435105553232332068307,15482503043417529841142397032263938256477944242594361854980439556400740442170029512148,289786876145961771415217476801295685077,2020866521188741886648400187949938715191473777589929219476523337396377581245349512533490537942,303083537579692983601881912592283473367,15482503043417529841148977845878222051623824981456431869263917575628365727356626933208,39593719909542588444285720059876825,1889953984792178935679095266432209307435037596701117789584637469120917170480747994,15482503043417529841148977041820667756908184473987211095591720489870988972456236291547,2852991839125254902354366276260814469273052,15482503043417529841142397032950550136313328648132705932853558311569676048817609512413,15482503043419075872788681090206343940930020085994785649190862462131542275277219698142,15482503043417529841162145498339710141150852252071335279870114288516567592826297390559,15482517867521148336352136591377868239111587145462453781945656462230549201704847676896,15482503043417529841162144292155331910268324667223600228277366072186341131936597284321,1889953984792367676708173089820142586210838974651464031236523073397064674554680802,15482503043419075872788681089372612489171510350054040256711314025335207712900013888995,15482503043419075872788681090059224369006894755592384334584432780504143319547593889252,15482503043417529841142395827060405062235237586122792599108487664748495105075403036133,1874199930892658875771428820134474214391175446612206994651710535813682627658884995993784554982,15353445833872661577018502614200776674225966730441206354023558987242051756784319933534760959481319,15482503043417529841158852078572802054042586783425746542772195564101811499360970872296,15482503043418413305139391204657225813489669032069031559445167470024389597623028553193,15482503043418413305139388794250159425004255719125893047701263686719898923433775601130,1889953984792178935679095266432207845576588342621709615635233260475523730452518379,1889953984792178935679095315478055848853263104327021358839002672735119091917133292,15353445833872661577018502614200766801198622803204953424208463643139021860369126132055580867827181,15353445833872661577018502614200776675431170263635449060680030556497923708675972178871855585957358,1889953984792313753523829673898141167870726570275415746982206260984942740636964335,15482503043417529841129230987132813284402324843796522889531927659483386014096052983280,15482503043417750737490095694775912922275645137808487170761553756330959028284038583793,15482503043417750737490098105182979310761058450751625682505457539635449702473291535858,2020866521188741886649062823004038410736894200054723759962717593295002371915144224963309082099,566472684232656325638769484351812992917353778513781419993093675209303899881357103931841257860997980554903048659670516,13350957987696808308074209946445361358982847273211701534935038624694639298097846585173728966481397,13350957987696808411826638319974366363195807085109109039650017992582040868106259546334933969016310,16554938541578173535429122646049082667586638953317498451756897780204335487103652496238064860141047,1874199930892658888436519918218699892429922183197527936407204545946892001959082432673097192952,15353445833872661577018502614106416862096143024354114507875461849140193703197080175187992950085113,8477801237007701033953679382124614590196463711585849027447825000869914405777151771076208964603835204540569082,1874199930892658875771428820134473009016002751792520786044006412900896107441340877214594635259,13350957987696808308074209946404914856963892028695532392427778949282163650520573192132620156671484,15219946644127604667226038912744842001694261964849301618876304728770813795025245908370725146990077,1629755613732520545419215162231388022038453394236010232659762469447759104435524585097670432254,2020867018754834146377765773546309409609837451204183208405238522971289374702364446054010852863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2800844070376212716362844624718635643528726260655048934455762165499150145310175991425760284375004048608954451011049161023944752781086773918065092018191041338521469813276236247616433238929963941463999891432008162043731854217807024327313428084847694971491568571942163305348301372392304060434053675975129374457692422306532326052028077049475928292259538985641096051529731801319034835856627692664869421396327126439309907458700892603534780415205302116213852227848417272225879073183566910216846688582868499465024812755864050854416118905653796701873156276457081982759950904907715813924901496363440233232886369225064545102096843682393726032261804438181289466538716241609775019572760731755673013393317294718260795661766032669746251693223720440503832771909186137708908686934804909410567982652212947068431843372481737903633708603268489027480018605634114085915147645348979283627648846420439365405876285640366698671679284964652006179786829894348519158740148305086565650916776691436481850989863454409882365417173417857052183615183001204564450067300610888719966928153776516115443083762658912555324911444006756665928322006318455043275798194604927559585231944033227468990610152692914853091322313629451365815194147687443390679574806193814405339390182102924597182017038799242077635727594975575722827920626560455754338151242919000802971425253721361738885013916193417647169244188020109880453164113053046904317533192348163861918940593953956428578293914673236333998742716879479182043167296199410908728909108451026141169662849574783047069104875894095988911772712349582122845190863806075534901154852227671127297872479639484030799081568780092415263973239390993822820380060128553417401610639844618148939072725169250661200165979564274044213393839572712866141262014210807618149103318361514480237401919674341118873106758601878074477009150302806583035213666830246574404977269984153077772513012696229574457156788846251455738071242611119721001151580846695363037488826903498615340825079172708468984840984397222760833344720041307635943802511922229507729641307942369174970987790083347848567574985732778339539733917434388972058260742155426590935296098615094069663694464207571202750662140134502400383083432310194824960531020993690086017658444648793298658804945137898315285098015283766177887867343316484920875826657903218089002053492327198955523890747675682635035753311676139014032256617162348511157644250294721750987307092903570387147141589401437642527725381559104862425903070623871307115979029950814055369740358469194794519677245097993592238032885156935861751946781532028603483251170004010498967282808008778338536537948737789026471441744510139989080235518126890456042730883105450813848128414724259445733033269737432330350279246460498212380201961126757008352146777627161666933887065185239736082479638380319202263352984386437625827506853667581010470934782274647642194144431759630141646062068519913494940060118854131671656435793462489812428321924408308054895621630186959944593131021589513090919085395813116907498805339995162662213055650307715000851762669960141081733024223020154850597802167612530694742545982114080652757384747015281459024869191053649155171800408145225933364737007736808949950575530121782187462994271568894595067008020405125968616977628884932717274461569847657220301299908738659736754877777923805246892851582752692780444882277946415630020846568898803987168780543621309090635311564507665783989469794274687014216235560606632814780638504560786097301622610026847688479691578015147996342693607909773346379607671857641011243525040047593447481663611215544)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [126832664931684546421399041179171671934902295506232721993699265670429946986844799731242496,124681802908693337980328392895118971479842797520585445724490875937978011705687400058635788614414636545,2281607126159556097548798677742900592554096012029095663014992138796150568030037238169772234242,2020867018754834146377765840951116006661862394622002233917173609016182353406952781440923997699,15420195428745190031914734464922006493588715157530276476509270465219403698725634481676243612997126,2020867018754834146377765773546309409585317522550328986671504970536884427764464620099073218055,2024940593141410858820384899095165257188785537939951629569641913174142968243666990741122979338,2236792334680197399127211896507415739923798824512054341040483576762407205983732991300369389067,15219946644127604667226038912758302227164657518602929420985964584388674980170552380370120141444620,246687807762297593584942383760305571299961338083474796897070804881139359975605171377149453,15219946644127604733926805773329947634298232102325642878473720823755416462075842744155876600583694,124681802908693337433915710773316173621073547593965640998009130048308995843103691099811876940696262159,30507200398628662128219472053147152,102286267922,2052702877929124645903210152585007542146583,281811021304280432974074240026029594139,150108592584295850751181792716523059028249712588908538707004780019636684086133015882347542012526597660,18323802805700177093650119856080895145246141556288662161240837447688204491765954662744498170500637,16554938541578173535423694339685907827875946206987788894860769791240935899169377378672146512090654,36997412991305459100454209546622496,269067353378484195140931423077196990442827130119167698880108921712342751351690106684839457,9809162813379557668365207738423880430771185112591521814050,30830530399284353119661683441014307,30830500683885788332508126117271077,30830500683885788332508122896045607,36348603698803543262541502466758184,3169272794910591327533938546218,271179956122074826550266030353585804844,271179956122054274811332581657615799853,329668097535028352202810854116779628079,2020866521188741886648400187949933693436471804756289288649979504250249617639553983531741091377,36997412993723310739679069849523767,4437085405367838472092169279035,2020866521188741886648400187949939920395006971832635875948092593268329472897594849628117014076,1412918410965138378109430670095694985932200525997807165,271177440786321753299694849295800604222,15219946644127604667226038912744832127461027892538970196585785897782822280320302018277295741212224,2700650360008570948939381839642366060172865,271180036964486970131641859677476361794,2069001871613459173593639282693170227156547,2020866521310180930827015551231594893612527419082881983616762362429074205934185915695309788740,329669314667782341738987399898625218117,124681802908693337433915710773316092729709389516278199944316426131106835110808840576897033216179050056,13350957987696808411826638319974358135271089781644694538195045849279417783453926281570896151877194,138253991913213185178547718289151759949,11062487347334487942603347811156493484757685838,32845135913176024243643988211367900456860863159605842040459322501484765337295739164240,126832664931676404458786797846306223824524439545644066461322407651831876615226305058969169,1039013191120359804284100945351297488780209998509549691984302874994714785528743878919206475346,1039013191120359804284101107120850519027976002764570029197431019847477735965980244720959624787,1039013191120359804284101107110977491684048766511640214102086916817581320772178765540867970644,1039013191120359804284101107120851724231509197007276685669000275719429627618225581815586100821,68845159485686962258282912248544469332526500840624141336957523271649416084701392761180447027318218307771299010134,126832664931689069549884882071984262571261024866585821955332540861206176812662984371607127,1039013191120359804284101012761038389204269915672723881100292917989424148726221897952950228568,1034831797881082648506467972662393900915754910876463412766450474049383337854280771311154063797210248910425,126832664931676404458786797845100848651829619859435458757199494865311659071107525869049434,1039013191120352393590389918884345620024746302850096290116289387949957678709720189620811208283,1039013191120359804284101107119205014470654796722415060014873669342495000100346664857611015772,1039013191120396857752657048311614588866062474975003142683603796810925975280628274099769316957,1039013191120359804284101107120851523364253664633180032490959304350122812287034281905397962334,3683345481402480386740053314648727317405216559508755027354497980156903027840915040,5659327426698670823455934590564768322373320288852559470449790438980028441953543178221387131186024731827217494729915897444,136924114771264948431251200371893474918,2373971310124390039708249346681830655825512,1039013191120293105326271087425133841874255068262953913289883489864949024597667287600383399529,249914984625692740376979467482219386474,1039013191120359804284100945351298493116487660378159695277831159497359861849797916103644812908,690804753951392324784143141649688193503487679615890626816782271979621146391256037432958139622117672718629538584860274,2373971310124390039708249346692825772103283,10741033854918517768612084730862527613207647232101650667128,103902921023254724395210551143031251765613413517722964152318761086399686728208035108993357861976708731,2020867018754834146377765773546309410026676238319704977878708914356173472646661487287950644864,19960139378827648578792758921860740,2357306247030429951114795390599,40567315194272303165123300609857160,8511583827505278840111142653682475921793665729451897579829200535887449574351582664355833686791817,149841627599977015555978646843117585561566999845923617323368610517421408634296436126117454120811239051,2308629783948037376709519607059730924836493,15482503043417529841160497783801219363227692421483697016447264039739620694433922815631,18724300373442406690423713635269206856200557512573071975433108332600016115708937324359690933769879,9119521700719049092036242047796189837441922391194913792810814867474107862336676586668719303484831951171622556,18824324472458768444223765541557921,198774839040538521262847820946224116212067358316196,281815158995071367797147947480680502949,18724304450996593326472995760477650327239229910851393250261723678439295842516828777935787166799527,1039013191120359804284101107119200394082412845295008610880856632254821491347270497158038820520,303082807224773112025065313769204487849,33330803133515928839272259717966800521873700507644491568046521529843292943223232927404,281812644075325389539402783025867790001,36347989615260735199092076455138995,289791500822568000662839604866769884852,2020866521188741886648400187949938715608312564705450988949993728781261679189646553767430330037,18824324433768419273541641257096889,126832664931676404458598069986287300521320232450610805799945709769218028781769403969836733,281815159173334733749390673818695243455,37970849813664483375029323817424577,18290428008263912873612699740255112894983752203283987145166786333765341829341098891392650419902147,163707095507465858256234090525961858784857899144903,150114232941358867518586002984460268822457963780427792297372357927018461364852754109607482699304670921,329669233399488597660252964229349906122,10986197227977548921017016190295895648914233931797322012363,15219946644127604667226038912758312100794603212436303659527805316058394569460135759221124534376142,561516921119472939868852541325568598437861161751192430394826243949996415080406689022741716357235304379781585625683663,1021393329428015820755960739063888110762060095911909211591683606177966995394872024795600132311339301607121,150108592584295850751181781863333908991545581850904939232083439239123755404270416399473089756334921426,204715715834702797636837746145348458196,10294243181892868959929622815618421195726625485265374569429387308925943597176223975698276810283232687096600277,10294451478153891495721204657750514061044490798296617391836133007912333229820243730666197231890106946558367446,272548616055606498314414161573393410511772948323914092970760886308392171804350215791843031,291120890849837898483242070461631895257,82523071487761766677097324126388811637796274018775799306167104800930908636709371368186094045806460452988429014746,314022468416377922510894476756385229800617077860060748356814035378114601953806061263333016986495890848488714589705947,47371563053654512604892,38332820851612734547911518235339422069997519700503786794379531221043006353890027061743811671144778600194772309732,16795825980666007460446130591241961,2341300877963998888197227455792690379527914,33270094730633875034960638699429317725401302592722087115317530651375496783027854644972,312389269266093624316066273632409294573,10055679010424442189701875578029000541693723229814406323501519279078538507422449213887907171584614636589422320,34401353679209778997006357381781237,354249402923353676049542225434547623673,15482503043419075872788679482434568230180967199149565548071013074512942149769106822908,126832664931689069549884862321510495095076295124761701517716081644382234146430545619588862,15219946644127604667226038912758325264831061782084640899281265774862434431347060827860031323248383,19554233685554594352275836454049537,3031204434817915534619780435675243025622210660732347786043482807042461875800643331,126832664931689069549884880426278837994522608302720360140967188286098719638211165561296645,126832664931689069549884862320103982941644310172479904598445493712450917444683092961269510,1857903643081982999746372352711424666274296808580469185893952564830362265402844974684459767559,1039013191120396857752656953932050980938602541284492956739720365267028987721332580647485839113,36195386763327378109177082868070649583534337168756807059710138692495198740748364136371582208728330209351106893334135467939594,271179956003210821818590253090073220877,33103031854804450847416890883315470,10074067314757822094814984009669420850293673150026278674829951160353847105594282647445994459684206627909801743,3179132787401321618626379355920,150108592584295850751181781863333908994838800848643200373497405405212310136508827617945285493798475543,18418567331989838239479334831396634,18724300374935347734099185873847978423489045659450065573443871553066152916718900352871865657857819,8385602143602226151279791555859784248406141632839415082242550511957378977415484521309091732501637936153106206,28474130902951606067579233810465562298567751749724302706225832185433848520349595211551,1229689590450551611840479634734299928243727873719811696269397605170098962212982842174635032345427970365221,35038538817944442987639435257561803806708088119407717782847444719117733836550846142375458589308497874355669445387582828713777,4437085405367838472087873820467,111665537438054549007984188403005527860,281815158995067740428888890052562917173,10073617124970918804197209167854558084587797710563851461565253360903146906313120086587545285563488458167818040,25962722379003040868005932969006905,159517501897453097896885473851262932794,25962752094407951443180841907820347,15420195428745189980039878486604350944431515640235215111572553119640366984994462968799708847544125,571202721504651216962671436178321637096434795962776482558307245116850239267870903013189130224361194919742,314022468416411519775952973104562765037197931533358189554072454335262128870835512335374680822669113566985180134250306,2308629781919687463113195265973909365987139,15482503043418082021314736016843423075601831410890803999615585405068293157069339760453,126832664931680927918610363529532857706841968176197676395798173934091558668726898204612423,199442100303367861586329596243494724669598908925584229950015778320242542216981274929928010,4679299420362882635243105192606676025633649318696186018733458767714767327877188392342110549641405355839985483,172635677703383090753350285883266671685484036525577381274156969323750659947105887927881747793723091644045836930305939806335801167,49585583556673600678815108446118906208063623688014770523227201563075549011,1211817838318189409027797050088055080667740933949542791787961600649476099517053653836128296034791937283924,4679299420362548858747254395870139053458814478035629660747823421665482330810305981662433101375322926716557144,159521964027565905987051476491411920731,233962301564951799341646976434484287324,1045463085700216556283519526053938842572644,126832664931689069549884862323920902161464780538074644656227825548165538637131123151607681,281815159173340778526134768148231231478,18590801185190290853949497017320236014343849431450270765089523694820767030916655599572916160960504,1306799945848732230004038913642264288827386,290170532924128617082427389,571203542524704830631334058754160766052987138691640227058788223874607534649452696970127007562320232683519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6859529013113162092641491286110232373928881163132217512850483267962296460108330016877966220863115829678785802028770366846533852818589087155842767296072273047235369659537593160606194666217097768979070604619094441779990041042020821696485259657468321311386845186420529700291716451107521690063913638119838749655116426807190456912005981918916428400261486027516533357079980255314025137971118531394166866379358995677291247478461285083829920580533514213640287285377124750278747024945869800984666219482553648212935836002445985396601417858865908030645868407202648239659213355509856648824351452659767602280291886145464516330002877882931529905282346292323376672562673887242362805033682467462398742093714871136637346092522026586338082085992975942076874922680764487013407858231931710386541283977280651392287974204991283273404467929884848959205561776292304195676214394000623489218239813560287193073043744301540128537361193693697589080608177331713354430965456704881580669495836759118847710410521091607086699527503831251303777409841357542517417273616757954888358582422097061159825670803738308759346480017896009311869040473674690645258723822922877037740745674607992686444183848939341518911301473846974809195534961280299899007593094706514947274205884651076791443035669097259591688838965616662515326942661888036013789549109679224058888485507084257957467043922643608683912588974721108049354733029306098220899920179848925482336263552652707366054340755837057218996402613175065865458157728366703056940403999823511247214110259828788289365478787685504065549228712956709295992803055593234575595281092965569247397636872338648424598291239587437612439019482981312294777297635280152543033645768127777583817405437825074215816117633917116767161823544712701513321527235389418560468454094958146873409559146063012208692763217077768139224390454683271260956462786995372210999771150006549809991149425433578078202682372943171754910981824062138379065576844912108976643757095437469490728609907505396367256585562266044991126285654199186864125552257822354980630467243691512786768618807103149302985942833909306495698706726615763391963180986371220775570883086914293782324564483250157623542711928223215214728588576211410864124242207543348956694607003514851090019034891822335223134769967609511923640699969433405213797246593236389085881587135070354022581592853141235523989540855803298479172637987308459778204919363428841159318726316072728927366277187372364540001709129223422775496254385731516853734200100981813025157781597515371895713839775998886903206405276790284089127163006447119368270729588642799897068073489635373727013709999861593818799644451918258004158512719678138429005222770806670346890421741874156884797835837109767749474846396683060125459958203367724875779932899170912843789617592859795949765476659900827022832251062660537223253963553713278528594188898040754747456373168986367933492217140339214645365328957995999816589734610437223957095652496949396154104583272358222842508703577279699944605186919999587920592074110690590557295711852188769878199215495560194262625029118957960926759564742141221818125384659112432745734795560566817188481635793248391440087210738164612757755665467965926432142244272572035312494636801354326385538831461926405679852642318322614469664077774996751903037187627855564966855670001874031973645456700453501848477930043883017149974585325328638109277042960007455217014261927272761311313230114169890978652133395062412732831791845402181097922366790525099808676850939911413140404916086232856100824910743856316757810988843037097842393632947930328594130192084083728170387919691923448144918217593150302992735484822115624763509463379498482)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [246687807762297593584942383761511265243701279287580699843299951081581560714482764148381728,5013511306762054386582026051628770816098730852909304971718433644259533043631726821439184831122152472978457545507264010578,4679299420362381972531888305564560305151672064352919922403485238369994832375830197780556522667991692201793924,232138551969911445919111560,8511596061657987516695355496538416611334182353504727254909111405210961658995109136612803772422538,4679299420362381972526416050039838202065606743562108709375034425872770506452342786032490641559941143616133515,126832664931676404458692426510019651702852019912564420426785042249187890676732447522298252,28559851261625537006045940329486733,18418537597247869988723923753769360,126832664931676404458530652019069219819792903327096704524766665792292684452096680315623826,1039013191120396863180742569045477503855554069224289111139744883885763202737930807668647401877,127620492594212726163191481059917732247,127619518642407311534230599734733085082,19473014841702500154664995919534492,126832664931684546421399060925427227044907175105704167546386724505504173418729286007003549,1113222863857305792891492636158311647044801343515506726019497310573244757822543678794159902212741731195295,1901672973109137063367110334881,2703893177414832305747809311140,21073691125901256268860326005602210055870790712544153641253630402901966179406390370343391337262913882968019499287913362332077,690847745436180829566254982986872195980884138897432952683670835291906898199756261232348650783461066078564625237154226,124681802908693337130351456139949815855433188808158604248829324373631144368030568472055732732024854963,172635429595547442012163240656898594082990514832860015999561121926636793982979098635019897425540331189859866107264089727240509881,21073660860232991768881294618371379292743631035914244518697777780269847575519512155516524470926774928022877433833824833509821,69726994937105217858341675035029196308875090745128872811864564564588889222784832337636642733539203519,15578505000549296669081767932107201,69726994937097757645448752925368563481736502849470120081932957092127419282869379976421951658393868788,427425235276350329306907824901472420205156817154213874001226517742462424992179769177577553321849797158500722931255747432857592080305489438331193617354430975]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 17041168086439781081993921315153771073816320974269811906655942449762613989091743887469855629552477166020155277833587335797872790267507625829220556432216790656966592430587665443421314419352672083741867856552457504159239911598238933274437029100736302295715731770030451016269598381973325116981370717988653735248401927873645840794023710851154059959378863455367786036728447768501840656501420310296417747265004040973788245439669271600792351816580132283939575332456688800945935791695024183773688981966141087010223764680874937021647002879911516161042455375862238173259159475496510224819742486570964067730026159121898283673264832174069187824566794088393415094749138685490228392044651499420953086205714222976684222816252985952578731423319314169319915813947484171286759734683487645364806934524630863869942979630615706257424939761017865257246101506035820074816047150853132604025382297034757600875143457198634615346108129220673591172166065021071438149183032380332678797850397109610201326774125863496499818523743126038889198651993937526215432547207251467709844219054383225253406158676371273182290528732924620708614604170943033358444219632713893178375334300091972490546134162993346284502238660521495383151813948711464615256330663574040713280568536404667773863786786871950186252438498570488910926183145472998864882063959566977765592864578272190826572310974281637705600767173030847799116702110938943162998823144714320475614650592063041769208444162167601939017454894914610115840395346360866817392386532411837970141406827556830354477525665368538448020844438007077445833008258189884088371356706208012583837675597922093201873041142941711661994218012497916713160434629411857930142927326776940111921837417616322421157950299364391283280214281640471092796323565660162850387193078821023294432722628602880204614227840362230765409236833366082558903613034611350830752179642957049369019605528499212187226547741481900448912979910008930786540233251406704846663171164259122033766228284758704746576559490801245838137472583350162518200300240561910630325639518601647870368933221693813877922116647531328829753771552969984951758596867022052522612271557088788560255939961006668239890743053935172964850962955355498243672478948126802678380175659935422279361100461474918718066318308827858248157122491379577969014727529869790190302567209740604179613559779973179297983579821461014471220353712772795622326097151231771912621059186664390564728741678699997078311583545234643574817217741146898942779847363985466249379672671658580214641782440483316826814870456107753036584817351992402394250152786284726316620617875455911140276714831761997847459004268068707243540640079982249496863562830930750666022282054805934085263262496284681715776282613718202695158722282810411209796300745916274373224683928871486867418473048654529352864075979708914422537874452446582453417444641927756216281003657758674967799166789976514124646)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1048270266334149468298528465710779717746076510076508817630507765628672733130145318071190370181959654841090,233962301564917944548577174166419577606,233962301564946960096413498573700242221,126832664931684546421399041179372539190434669246073976858180664712673785815770925823695665,4679299420362381972526416050091718486019084622558593707380556778092193441768899018206246819777072069028715395,1496748683559338275923789573420080080966150396565920646,4679299420362849231924179741488918173466435371312020080407766591968606424153669572194576750332479852765092752,290172598959570435332152213,1306811905006402314821028179232654237899683,212686865157389938222717651478962510756,7552964202039888681551870985883288603421395771230087879612,2572472061267243183443895561288913269230520008270159763331645947242188315491537231676507221227140687526054365504591895487,154208866078373767876474032974746360769,38332820851608633118956784567468864186767276202918207466396733452003006431815167294925107707789579912635805178872,4679299420362815857126744327482985037570399405144699920797147335257229827940554238908816673266104577653513214,19807769468527033730430043258792050122543531281065879854517181832083450276795156462338216290457635516130036235974079610492554914286541823]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 17830734235384910368418006093249213315414224250616658499143280832707769872180339786223535625775086041359651483072334032112599500716126177160029711145829188627157339153179672580466392012563724934764757614034351155081355796134127549381059434333176670521992597676368244510570640967851015265680759827356599720016287493213992673374365307219215640820075716095805683616294830398294731635595286125614649769332109318599483597422063894228628278658238866519318210775506641297626142053055646336169675482780669163283764841870309081941568709160949194978446105762718408041727048503036961766650647264806545872289772878068397845079366584680203700452783883815674045099936451797757106567714013814225382891369900552933716596904995967287781406472906067666201137202804043698515897470247706478739927902747026502631063657399020358654981324734310942194204888966323846140540910238846779389988417970959989468657113162648125395431572059926253077718183434533654077753855686896267486332396916367615073210226076296430200667592694470996793635421633104484888356922116064494757114274009054505814204254763098723362022695262271256974568257003151785417747713486881497860291192308143578553499619003093546233200781746113375996532173068899956215762939324734028723709350241376543966652598089290678282805130605983409410240806995517132137833606185677380572185592652829119675005018222551527189597899464940632836107530843125893576490050945881724963295767611067171697908166647921392469525583510136085905399788941106325226188237775141858258333972612218129638794952773506516824913173453330622630855538889531004160797276663909539034259382511534215894272492536639019950747174215863506557964873920268343028302572265779127962204984881721989513866769127852550790828928252671125455662899454577704888377782513776634097507857289359170417280008868239449392565333824194083228952230782701747670591277133374718796152418509187477922272445261192396194943037556195882936577887733964331464760055269150224543990277764502248424939833747578105032438048914671332726198172410880878498215221495622150992699053059694125628930712808845174394916619581461328125480859784346911814144227337202423637510360475497441811689403457771933187082700423953827644913080679919409180139433030133429198831241614739870322147575986269267118787329953754459231192669681655492735765460155245842149973096768313516682033475792997237727380166311034123981012334828522153577305327154316554822248709951827731507992526340193720300959191442866008135843518008484134248496833397566762077230039041742683142928084414843475808336857698062853785395127796272823407545603725753831892733720987578260618008460093535412772640072150382837968141099963789636434763979959520008008702597178756951649726079369008499440223495502131652722338675994232049861157825039423136211573964920762049803460668687793962486623234539906253418936092774889380700284182208096386092890376679373560899089)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [45110396656728470197317215730113724,2436540451517046901664355392701,34400759436557670040780546606636222,247185130998707380227097766002827790184177921487356967660978226587208002222795212928326847,273045939292016284073145983460377897939916848561503769213021930036959641258329333550030016,250574081778457597195904783995239505089,246687807762297593585009788568107066698405823075100797562602131542025524671214539915926723,2020866521188741886648400187949939920370487043178781654214359040833924525959695023673179380932,43243335317791163621579481021979846,15219946644127604630169855485833716109079736756303093832316045678115251878288041983864333996924103,281815159173333524528423154010167712968,2232718262727528426954675261250090321655385559895074725780806468567909188132891317372298992841,25962722379003040994113323095039178,150108592572065677964248173174085135334475140894327100739970449851007375169585619485355235583561309387,19983776307063703390506008487597511636887542988,150108592572065677721392308759448789189977688032200619885365792389528430484116218108875470180122369229,571203542524765946684949364331869632035323025043240318189558787135970473773000777164224844087254720978128,138856393785606277432975212465941412166211096681681,1229689590450551611840479634747870859935033900215313899116852127676915053764616699099818647399812297923795,1227499879202202415735092233646118119732307413193008097505666694899624215663377265318106720712923611929812,45168465894727639854856864694261609918494913945825723127923186059844000981,2060145019191591904061881326806,135891462873206274092700410625780284303087264249412783222746840045514229604094647004495722216774966487,124955209249291213620898001728352669602722633924097810832143976229879902597854215638416671296072195288,18323802804207236049974646292231997285649142396583979238286640752134686709318570781266660730084569,571203542524704830630666021733378686775586760688733973312382132064547180233214357793654266772741484027112,949721497678326085520799349680433717463169386106528410000765251293900771452093794742407702311144376245482,25800473008111846123168991139437803,21073691125901256195475090074959136307631119045452623377916591468295855562475416333628534138431473349330579276078553670884590,571203542524704830628966149399212617897349695977548191488939513033981465147138529308705842990985441811695,285804709508811731431063030512051756272,43811946043038317049765481429507314,18912295178802991661134153389917943072250141939,11574627622626413566241890029462239166208865540612387675381,115656466502024082693418437148129402111,44217762628805878349397486129552640,18824324424095979590810715439766791,343615579006593158382684746884321713416,364888988044835015278616128166884973834,43486615311241949002755769509190923,15219946644127604667226038912717873826298434573950345336467948824459690118633627079376055479573772,1039013191120396862276116871854256533534115596137365037980555803921716677112107733663163358477,30587775312967424449863800934931727,1039013191120359804284101093640879394992466961542691355885492652127483992724810455509303041297,126832664931689070102065047835378487547935210507153905205201978510934883305319376316800274,271177440786321753299694869087009905939,247185130976460823536346691371768669605774304990878202332939475504293244959371892696030484,3683345481402480347245332223244173322651827214369235442713707920175028621932764437,2572472061267243183443895561288913270262562857265078332257610085242182734645315864922956341892166030199847267019858910487,272548616055606498977089665471741750383629542916562878869506258340469818515866275443645720,141577467679631447784695923112464358683,348932491227475346269392866984326143261,30830500677841159234443774994193697,15219946644127604667226038912717873826299047626044219559621699541431476570190911223175345354317091,172635677703383090452718487299288097943547083075025682961669939441243935743725214867212933924913614475318175899657331940659567908,1889953984792178935679296575052446683859206016918175737508697203857359519660383528,103902921023254724698752565553853626204389249438533965722786488920216859880557937526634262402778275114,1039013191120396857752656953932049574426449109664916084275526824230018267092530899102318468395,249914984625687904230690914217901071660,30830500683885788242436133570354478,204715715527662235232439632857025092911,16950243382032016258489582540312572082906766643,16950308711590272831140363584301844052973493559,271179793743935201531046476143653559608,1229689590450551609353681245952755033172727342630787078137519710863208854968015841425049406025779912121669,204715715834702797046487874998929104199,25962752060549764190503218990456141,2384868321396153479194634822201594236050766,25963197756447100751516811624717649,281811183622982011441178835392545430866,10544838512208173093143353877486380855474323731895815511380,33270094733350402626271250918295321433308624280039478186374625317826000924571340119381,1229689590450551609353681245952755916717579491825129748862271650214055106741331429135961042993846804553046,289786876145964189709578563828674338135,8367254154674305615855046232403462010312099263022134327878695430864230846383660033925709581447955376776682842,32453915510861569230414072198471004,265862394982954168886102676221156924765,289786876145964189709578539635391995231,69726894739372153704739725431154864596743676475797353971844540630785487349425996773482318925646798177,46825518616197769787405677231235006635960620501555098592421988085984075110,297767842768886324823052404841415875943,36348613544294089822331009730649449,69726994937104223029713972373979397479484363027094071840404411035881307007139539780043303500376022509,22581427135289880747503,362783067032276563477014249013809705057241163922628113228344413458677105958385,30830530399281401442425111318011378,2971918885128409608006512918583340994215511127090714147974386313873407658073267700,13350957987696808308074209946674525844778573997005356825837941557526459202995618216899738056793589,1629755613732520545419215081381167102618315718993754416886902757626015082395211579327114649078,2232718262727528426954675166901795518529394720855606705490000564372782860300322692553103384055,233962301564917945138836955728106528248,2177973983284185192088931761632634967268857,2177973983284185192088931905767614252424698,5516518345920857878089835912702,80356661767205336419247791762621884832238187194489632492887551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1256337870363916640042413202512469986956028032003770369393223152281914193506567730328313675714582598023407376040982162824007951933449319331907350852150771117621555281941395554346842463302704061766949286916361279666073682259020235030412233365302386642521148193668497103259068560749942088732661479068457968954160632656189384289527068519031114624503293659293917424057212715315983878296735249634362286734147622312592127160936093430392345157222940335362066424716977939609579066035082637295120633225383235655856264382706858438937313067161952211159056149164888466144328155639099274006719055590974746403603842788992059626327458405502932594019632292531639266567130843438665557289455983372142661246767249429396417111324780306034279869732278141014439949797195898377030975919868064420518369999956843377765969696265343842444824864699073199243346396608964661737218842160965248737924300995495720737825688610073600685088422659166944497302058559586517827230158101481411948043769166764266215954413104955646811253108732578055012500661183377771161514857783050210680203398728758684240267022489693922407639852237447452292454498088110565483297711753755352833723227718619303636771360009967440145687841638005350855424803503760729835809100141271605773772620552190251110658061914317972797833775132506476985160060557462631003797181534945995663395828658157970587332963195357347183086226459200878102330467287355002527464563363166819739758382517257650527121570675104031262512942111696422074692823253366286723423699464509135251561202223029031212230215642600568669329988734597386591971290498111533542420920679382801161142531755773631065260513391816524877137652352378464231245630401668507897591272414014923371739442354599332503476326643322704934222948369146858246595298438124980727975346653436490439572016157111331558821505039059444023883438854169893424000735319765105584886545677723308535697447084607168353298111203323722075721309098685883860348097436458404140975426806748225121219204719963472371215999614800531927505813529879570277461727677806543087189080605332095199656927240090239422813066156382045186033050965206610580356941375884089723367231887642520661878250510589816882421755164416952480220840859011880926766645228922182142400223231905708301419116508815902264453836989875426273192669678270315070782857856957258985819398042182387913240092894198783462622689291891522612264292313870443362545591209780319140495946299992899561096332295909877731903937405974556346136695486395211748833940670910575045866028545042468220470500406331499421966792522429961231330157963887918867459463033165875916227401253097578707506389411509484017530034246964214157763406204620438888484439312067840493913666925761420911991804980687474163959724569428020635678498219340981096787988617390220558449176156636388665814811131843038878969413259690885125859974957318162133233838154541963162983950118342369823244456964331674918808242509281980499624412693920671175843496562314619312557086031606962173484024520096712043502430567706038004287906436996410838333171114222545333739915505814284868159913615330892264207003283577484882594497919416307750879818902160664185398516426889415875864472167508603502695195633208873686921619442591484059881330292)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [204715715884220399208252957143729348098,35374374528327423139978554136731139,2341300879343272075559443289185064362352136,81757177277072145103562739208472829451,126322240952280596559320296090478990291567097568840629390362732515116450432507033233807742043558256147,1889953984792178935679095266432208941613580691568161021528657539400962355768073749,674825195138235192966338865546410801489803095344001920692155836714655407937246454330810428572958257676721878537084440,303082807244587406208585174108722175514,329669314529129430709013854405904571931,2308629783948027461099356543830505127419420,281811183622982011441178769421579329053,2236792334497953619381670689984535169474345215444264371133515592460758521827117246720498736671,2836713455209229205919833761944804426292776,1643332912029678093537122084878027135167694210394136106,34400779243598298606864944455753316,3763488853013401896058120707691,30507200268063640285884836541603436,200602340649638467309850074452056441200032125427318,44285042362338447690065215943890150660581171997387913648862382959197691511,362783067032276563477357534006755492452499629589650866276928287714950264397432,69726994937097757645344973356125327975535493248136471351609146980535544462062299535358186861906468473,69726994937097757645137469409083571520669958888311820894682790321413347649556667376439089279583493754,9078983915854988143284163441840781414294168665140861288536344758184481438437007351284992470949499,1629755613732520558084306435543745893944800666280381312951699100041102122477942875515695668860,198944777066958074391994038358323733158990892226621933858502708554202159472777829426929277,1629755613732520545419215081348256208125475101158498152963536137817528309998356770449974107774,3169272790188116745079097400959,109371047835212253659743934213660280418516922088673537687186195189695080812993030818350348583360274048,109371047835212253659743934213660280410288997297837227536446024715316166218974304622535918064094420609,74375036238684062869783866915559681345897829704833935675689736256388491195867986506399248265815268994,74375036238684062869783866915559681345897829704833935675689736259047271943679591737199419929966026371,74375036238684062869783866915559681345897829704833935675689736259047515372237931329285421962864369284,13350957987696808308074210719400505697507036221386362090407965995158613927562972016560763306516101,13350957987696808308074210608972564148858015622430268293975558755940870372836787133960375725727366,1629755613732520545419215081353193525266460848780100831492254359913777778696754401436437585543,30830500683885788242436133569863306,109371047835212253659743933311795308772038597252814592866752411659879999403464267675962002538200833675,13350957987696808308074210719440952198521606115458645716467450954460382227237568872026868390829708,1629755613732520545419215081353193525143855215180993712785250610388544948142228456908238888589,289791419692917496797961727574533381774,2069129481395296976457563914099343244435087,35537307283223929161876976973848208,33103031852387927499872723498966673,716792692533136031441251313648817728680272456944866250876675623531010091421927823177992197897408521641618,45397622264044585548961976750039378256435618342491454620410680495822632734099316304827063643800875992633282338452,1287211732447286754534100805216910468709013154256133781,492584904210898825595850774631455906739437466375319982894098966721269433487267713043371053341972372130840012143042199,2572472061267243187924205331415910193802626836603103439652527319282545417470131985581728726546682096006081577243787927192,2238186924755873488853877894137232355882773459022172335261506958016534672528481946,1039011698057832624088819690401221870370348145332005243694416244847525672635111943196292423323,35039012928741616884633054347507785756296091942076696829281589100677080934035753962071707305245541869900483429318917800533660,1629755613732520545419215081381167705661447021118817971904045600283991601928176051867643813533,13651331164623186266164451968417080550555405651133340384825699784463103347304524205250489127018192,233962301564946960096503588171320630993,1307903929471671743788800285110698821951348006297650071243984567527789049262770959470074896189,199442100281121305557593491997050219043471559315768034853812941702181399248566753646878528,571203542524761871120844838653421752766197693494427881989924911764130009359817533358047108216371329376067,6459063306170566138565203010856980202118763786058957293362900482861501093081916036167759130108763573381504839,69726994937097757645285703188054619293428457517248221206765008736308976999103541236698720775565483848,8544987156874760622685410224329074441766179245642977420011479865538972999059780206492620900540233,70000534789118039021038880557703831764945639129573354921629085768343175434240225994433629219141721930,70000534789118039021038880557703831751780999750478036962931121533563561811138083050544584350850359115,8511596061657441118809289166858109825699790463265006178630709063183901869491321210276110411243340,8511596061657441118809289719038257488945619417737475683423274705283075359756056481999703730560845,8544987156874760622685410224329056340412579690247018577579490688512836887704156740222727648190286,8544987156874760622685410224207741517727542796918638612366431068703565987271422561688747865546575,126832664931676404458422794131850486727352887085438108779497534141942985413682216335318864,1039013191120293105323399529528121999583721744405929899735919192590834680161963965913054322514,69726994937097757645285700473735802547662197619587538356948895286521503605361705552094953487973228371,949721497678326083034000871952471442879230333919171060824059934799773974088775910303631168246754208653140,1043089252548188552573902615264669982715128492419636374957248467556597635140556669203592257365,8544987156874760622685410224248181437728195196824677572331759314056718489064419720932538468015958,74375036238684062869783866915559681345897829704833935675689736256388491185964466192116201667501989720,28559851261625537006045940597923674,233962301564951795799655928293380366172,1365044731868317484069351657248773435774829307583799135,281811183622982011441178789212788629344,115932800009561289736425701863188999379365375477832183238354679420939446363753921308947477904951091041,230707273534201530234264558890649925716020450852735546962262168498466626740069,4679299420362381972512489906609805035645461088198761230309899723736209145076850058125590451350905105061879655,135618056532608397602153847845733892866934374233650329238811247708204135299887277689789977835238334315,13350957987696808308074210719400505696502650864952877221148985646452396375881261055643202034868076,198944777066958074391994028488911999831337367416776253222167294513461922407309933214703469,1629755613732520545419215081348256208002869463539993911763801295973324089946514484235959312239,2020866521188741886648400187949939920321435213249660195990186011378965020293398350363912052592,126832664931676404458773326101499893987962455006268864408213512644611000867129090207129458,69726994937097757645204170174950156859495221849681020467865714866056629705411716096434775612701548448,13462183221194066286242171847730200170996240415365596880802,314022468416377922510327035934279733441147882444072553773916967989605895200338812666452035703479445544988602637492216,69726994937097757645404266144145735221357851130552682663375680201687490844245256945629273572089536511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 186475065907942000180898408143742664296178870034100174363913667900970053583170205646870569982825419313835063914991209691790757934984992620308675139926819287999195439863308657683135401951361772100069981754826427873505536122169857902837945481330214966531802928005937018962953257183463113833495215459567715735457191135878580479118138338403975836651541752872402901650778710808111230560773248166356115473531187094156067705246159437611763752430809026231165584440243804965122586759960783691311921599467378426706586998475051901073186115184168639809169708233771618789757542081054823811320497555400602257866106771056159784921835259086867821607234154678017076187262213131441078954667039885494282250848302060385070078273722704810020526889778339284319724475107652662302698137802670168487120987954466487082802340157772547535226337666971007142683420682650923770884940919746697141093539413139127567218925432904487327835041206753295974235088950545139122982939927669436304068349898687291429076848004718187375921175798958569125787011302822067978559631562269447733103664935007550242450967109072033377614339637270835960531392478486275121274052129071833751420030995332289610419353702802983697641344395195059940928086876984479415353707119176103937756751766509552475826508336125268307173770313061627404426041692043439960235938586850491788158183688069007783807323607072454326796523253773465628163538222827094254007499126880097292388579042382275111673719670149642343320691328547064775357375938993252666569944992207186290614197732528790868074529253329550610480724844794959862651836868149719753711783135067355575551604167822139581230646739525899296904875022280218095499191161283642383899547200212891324030569114889385968577593394484737420591676021568589917219948035995878050900149522241041809299718008007809627122364629773976390014333914536602912634133535329509118363198345147114839082670350797028932368520858631375878548055232084138206783083732549571790229669379105612939629871171216142711474882028119278014718343056179478599058703726610146435087447107333105268844361232247132423167088374469051650835528639916039303902535755331950572612797730188206260551053641678150104149363236375688449353929847637664666742237811993542672052736754454577452292520137983903683933835953203503795497597425375318542313789771789849293203164744665264236319812861738258366303460743573444067805586550104541373755604494439244744460199311302682124154741871922076911090731924978619184216898561959877363112641957117245330352134988708163003625326074637239654365491566862233987207200150140410327081858415034062427408623231721481633183996390698383432784000431079182883395676967154880968793341348600927612235336595445244478330485136467553440611218342846623656873684390670452891994358226072514468748482090571213367818497014971436978224523276620466778348089921853408059299953240206711194258600397558592345104964377684279162564720758228749857890138310860609057630321396861875635300796010502213977480204020477353513901882645646657983217704141708366135085712223262032762309552741242338685486386135689580821010188603896479578250447966295213021727156307842675473307226173116812557172036383120450166905771570671845384418003132310967178597216843112806556780371796140210706777178165094298209556152134664816)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4679299420362381972529899376869333022932104589286048547051145573224473285429365566780028593593284892093948211,69726994937097757645137457648065949987419027750247459786880811011276063594213136910900951505019445593,4398386887027041974361171954763558947319796573608021418754818600158748056011034773387199558034984121107336355854735122778,69726894714923245411657546071704666841335012619551526185218030029730173391319377930610066451820978523,38332820851608633118822317314947522852007617234524251998698698536847025316475538256860885095534172709943827865948,38332820851608633118822317314947522852007617234524251998698698536847025316474208704346546521234542119727526945117,4679299420362381972512489906609805035645461088198761230309899723736209145077580314003004740033546998845120862,5070913131451222756199491346783,4714346501600092891179363770720,38332820851608633118822317314947522852007617234524251998698698536847025316474208623216908106627860423938521801057,571203542524704830628966053052954716224871862831217014058345561900448223624902598078822968030353533542754,571203542524704830628966053052954716224871862831217014058345561900448223949421151737249604737118960197987,4679299420362381972512489906609805035645461088198761230309899723736209145076850068029110765633947304254873956,571203542524704830628966053052954716224871862831217014058345561900448223624902598078822968030353533542757,4679299420362381972512489906609805035645461088198761230309899723736209145077418044825073802040220616449171814,141359589685163803053691747621036835638445879028183847574464938075921388036648918770312511258841129319,142453215047555309015877998734595646321122463743630453792677823379126364536248606731924267847352656232,145460684794131950411890189296882375698483071711108620892763257962940049910147748626356598465759355241,146827716497121332864623003188830889051828802605416877934109360215059888036825997361446951909238874474,145734091134729826902436752075272078369152217889970271715896474911854911537226309399835195320727347563,125681193351900365717608918092877900927466558154342077005955468396244889972327511761260,125559761724748835274203437506615349883749202508343281083885033070065455441621592318317,4679299420362381972512489906609805035645461088198761230309899723736209145077093456944354585679034671270306158,334955385490204681937490663168535664962371523870040183005731943250747843321367251061285385165448376938569241020440943,4679299420362381972512489906609805035314150300313329852734740675460409929613772267562138738590188507792482672,38332820851608633118822317314947522852007617234524251998698698536847025316473544090417982333013544233615719768433,69726994937097757645137457648065761257918928568263795661419135974175808538057013689441151513742385522,11062503686205093260427672151650747020260319603,4679299420362381972512489906609805035645461088198761230309899723736209145077093427227747095144330680980316532,4679299420362381972512489906609805035645461088198761230309899723736209145077093526271415375313437460428595573,571203542524704830628966053052954716224871862831217014058345561900448223624902598078822877953962939621750,4679299420362381972512489906609805035314150300313329779165966843088471851923859656194047405625339044262158711,69726994937097757645137457648065761257918928568263795661419135974175808547958115413980994534102901112,69726994937097757645137457648065761257918928568263795661419135974175808518247554471131867936523919737,571203542524704830628966053052954716224871862831217014058345561900448222975835774155216885567190034653562,571203542524704830628966053052954716224871862831217014058345561900448223543772959664216286334564528398715,571203542524704830628966053052954716224871862831217008064361793244102442452172555696517371610625053139324,17522807667229835812751983624042292114721563532602180177110684206040633800222619344149814898139517,851172729022502697769473204073656891447483207877735087057657277551218406717612426515694498787749194211710,4679299420362381972512489906609805035645461088198761230339832008956217783356161367388061773052129219704889727,571203542524704830628966053052954716224871862831217014058345561900448223868281609802328730075521355981184,4679299420362381972512489906609805035645461088198761230309899723736209145077093456944354585624991475741860225,8511596061657441118791193560554902497304556709995697326586521566867747819026998591076103107977602,9761701313196269058246282696458734974746405465763035679656202954446471524174419289311435725961084337518616976,199442100281121305557606983489518395500027831132917532997418778958380180830405549580624274,15420195428745190054154052935374857554118695020306342567484623957532245007030514802181917595935125,24345959509688459666299999541368613469030369123782862891500625041958375152894132625816,8511596061658291058709763557823376052711634170081765713872724994080073800146463363831699705438618,60277676143728018342528161922607141350450698056532576224237386665561245370205789981283844971928924057276277432797,2278354055444676372974386083211637128809867897630189027843297538144032735369644611993714767416333612957922710325896215080052835480555340302308467236996016387569333526173050428004082175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1896762470198914496775956869401880059236992979464975995065854659544268480123767664502109696874384173150652418534033602482339937527653581208905825245942152464511710569770450198608720418260828404631118633390336071004246387818937357753476116061487790906838212394875637022390003478729045384022067267632934249214324114875358749877134188516995868017645195934998243199140231170958950745103495792041064735981719450194214241022754118884130698689039770194546589642228542621751635344456468953345049790178862948592595836486002821844972731840381884805675076228469645925755406780115490653644717604958808618880157062477157281861253841605628328342516718092956661577569037094824555495708282505535306501463656124025666690400727270153048450629927952842046691566322333518090955433100499777954083744076784366562098190567640960920462496843261119298426957939415708246206588358154008046014662260026986681179785495573261989405405875198413398983474862071855395030788368637824988092257510998025954335447462875310941831358476539664522452082764119177016938643016278886244667352339675394897463893256214629543996623017292613965271395535688924976594080097909147029877315818459176194880834003161156331400411632089186621359697156865009236843759691563819534633219709621401935833945244295175950404062583210306385201361365612072492280487627704846788045690806822367168901161589662138317644749931820354584265202858369428680478430006721678577186355539718574974382464478141644140655199928551196734392964856441343272767101857402845077163395043767965171611872408281634070491240530039857596585969356452104580160585159218464277394428788050021435158799762606996885764221393213610073321269777961187829844545337123180763142342044698328559548127039467962919057973741686941783247434106673552991695625080328540163625772492902979455957031149634708911159957194621709028074695766042509310954576156710040686979004059609268218257400988111993469924262296946555536851796994329608285687496948255765976120713250537711235982442173400191032084694084893653552807555008062921670566154415367373359162585489684064395399379951841022583468570116881399131585130053806251496187899170543102282187779955978542672947165267364501696803130327804985584727673132917000096704435539826758485657774944687497501947841140427839133608610944979689861967805972161812349721288672474400032617946236618179429187763501751039878006495042396338486745374204691839900501568199849753830139951676907148039093062627451340084104445894627138062031123760598526764749181441537010207846917096623234908721789742294694333100789019493941918103326387665883962122878722733090248589449974720540808041189159230281545425685729995244494529450991196900526916650310500764927227236283761532603568607174488571380282140089505824779101081297467663762942410216980533865097126305912888316026999228482210760872503233819848279738764996175368937796378388719858398881702835877018747528936791346069199339052366334490471718457923434335224334453951924712874352488015509827957921848349206006850)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [124681802908693337433915710773205745668000741947598631140077743248482387975827469935004560534313116426,15219946644127604667226038912758312100794603212436303570324824521935902003317262668627678510457669,1039013191120396857752656684302963821010875086738956659502014339641356420564650369929245369163,4679299420362381972512489906609805035314150300313329779165973785399693248919903217897963361259747415884407665,4679299420362381972512489906609805035314150300313329779165966843088471851923859626477440652996426799373198195,314022468416377922509392423444050107203646400385222672373339738413850831392556712389013796323875270819961259811775348,69726994937097757645137457648065936507445694174927562453373267501460726775636089937336252436515496821,87588128273402520507124119655136813255877434996525862426682231,287035709996600876954833998055715922184903853198346856993467225183984533822481830158504785703222957997954367195169492970415334268,571202721504651226412298617428452102497158679620360459809805650167442656569283348759968735773696074195837,295158765741095452039111689706598362298384628233301944996293511113569911702731745229233823076152954314576615103907526853859058559,38332820851608633118964920278293247420473562816094833358279713802251600064227290384123894130358773554027620836224,38332820851608633118822317314947619193739739773098442739998170726327481984845691472200436415887411933973395383170,38332820851608633118822317314947619193739739773098442739998170727789162158808605780750727159600089629895478584195,38332820851608633118822317314947619193739739773098442739998170727789295985073819345687861128969913501358403724164,4679299420362381972529897312753996781599663361687935020368671448256227320908426041895174200835971727470207877,571203542524761869131369389838536746793552634150030120974204846553612739208847772525542637679137110729606,38332820851608633118822320299008521159895518244064690005979876988408743487577628195001974659118086700852517643143,38332820851608633118822317314947619193740071083886328171449314659208263640960864264121998926593991712903102833544,69726994937097757645389439328968987026224874825416441570348655420618680841781587205668138333130302346,38332820851608633118822317314947611788474445362473663670447960893745662183260378822178895817655939710872509850507,571203542524704830630666021740616244519601522355976685304940518277075397191716655722376053475047437869964,571203542524704830630666043976315880872977174788592400254540323225327140015506218924465232494615614038925,38332820851608633118960858639543038893028455366153913288149698474795544836569022558412355228642364182087344432014,314022468416377922510560626919778282868522140466540374469357655413006248848990273842008739743071581232260421731328911,4679299420362381972529897494908843679257026710948071854277408292345061657314993650658379621138552072521753488,19262901058964509275103042544669144581410176131956578286791733508984210904503674453166631421635565222910639167860161077926284535313572753,571203542524704830630666043976315328706291384326208232412940621315263182397596490776478277633077265146770,571203542524704830630666169960824283727737529213620524109542510383749085464272543721047333299118950949779,571203542524704830630666021740615692352897630138209405155727031584413233072846582886089148023319386235796,38332820851608633118822317314947619193739739773098442739998170726327481979401173601465421000473382177471723578261,69726994937097757645344991449964406604772205006842872260470041612598668470894753542131850804132422550,4679299420362381972529897312753992258250146391462670498300596493719052127380035961383225957354322613030200215,4679299420362381972512489906609816797436024259486006767513536544440208606068974416290467373067369652726899608,4679299420362849231924178223778840694140411540317741066357267301926985909733192861049029024256770913192747931,1889953984792178935685724327229482644961373865287540387918786311052510638996988828,281815889340080464324028177186423055262,314022468416409279757704134732331525459637264519091153838924027257945457085615910909634363620804095887045313576412063,69726994937097757645152295318971839180907192919755429541476284329735541811450356714104380827803689937,2047303554053674929165854596294736162235347,571203542524704830628966053052954716224871862831217014058345561900448222894706135740610203871401029510113,2024940593141410846155293167430799934641464880868059631467906005700531266779465480046630773757,38332820851608633118822317314947619199168156550710170778991001449771943236631222145815800913340862414520349467646,204451309927572697730056192778052038842906406734411250253234428391393386406221685993096117409555059287630527917358852386454610943]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11308972664836355000819794173467762614138384834573137867853847551665463881984929351749962512215670439454807830070431449713200306530569812041023875978739282336455488475573726933739073685602840373173004967012270505396825684826768984955913871929399055997754507559362877417553647528008901716759272908836429209915135168514413503126224170135929177646887952067249518738821888537926533411638625728760647504395566588897689778341139182454472393769632559635733685684643903428091994686981486955966531141828986686860474070811747743740470362478415940535601572763895737089811682438860261670526586902626765683604968460579846254157824980802982148248021882233271960455350980352878525774532290010800050195215330461051097002673584427511295630421743466942460800998843337706627001035166517239307907046077163953853883618587093302401389100146070657609278029668019275538553778307677266961103070187228426595362193688226071943446921364572447513922523795437031447246712091789862000997821604685125175045133123922530606272592606234249165439989433914169473602046869161032102331314656398494308066311226001317063667949558716873651972470606677213955888748848574271566289559428618403094152953329322122748700997720609386772212842828332571563811272623783891611931505336067875434408836960769526231969924385054885598871929791682551865422993028180270763304482970861365767252616896903120353092346967725215832192538549317807675057438462788433087887747590956562789468873972429796182198891620520429020544137145594951103639844319255381320674534716872523474343703735744869326080002601870884310945936579579299386434583261318065833237422642559447896902100334494796208658369160168116030776108726467969638368996701498073286491554069649795177734891308288372383402701412095387338540516953250112243071305924379713604802549712495139449608263172081388439624448832996015187079639237500132531003319964244058038677986020097413568959034339041728227455178455758743016316294070992721976218828280835792859576785780699885540989251506956440004307455574393215313036308365811775098630783959176671266029834314768543176054427414080159871941068940637274223232035854351494537906237238628037677805749572142715398508883761059867734987529949881843182767994230663071588280417380786562310952790024239244732448443042030198739888156494036796872409798965591752294892455341377926326135755685686655930756767677199209165262052660804053205366477237664034471595810544913296832454217916558374534389401919722108912277750042485383238234787460721268313862504483716319872264948538085088476795863292119942634753654230676938887880191001313768649654742596676733509101697048102462291629510279564538908882599756347334592643146482728215345885270996771140089069184434278839516669578103357652908728200685342749384850709381147806925785467589686388298973682169052998586583750867245112985040733414582514109420837166678830167595025823132067128299493809781740609561088861132330126457484178597172285219221204616796989621892810597625349784588102348685676640960783735711527196495814012510249979039890216935979553290222374362654703978421864)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [314022468416409281124836157669973822288567626192099371445301897832851451682323709453562143365512708191727143237035012,249914984625692740376691234898991293448,116206206350159166773347890576972697333788707947322257332184736747676802003733159119106436607516976138,38483200975586846455017995038474978848866663479818267975519781643457743727212944930236968852166195501613482877963,4697656369090191217652568897455256204092493442516001778173503848432246528615141597830973699326714260863689742,69726994937104720352950390301479777849793623122296773729318528426708672794796663588578526669857465362,571203542524761871618168075078587363111155538126961502077538966985245471550607888048786834708697828140051,69726994937104720656514657599274355997815450758339405975419777785489887953397827588178156731148379156,69726994937104720352950395731442573599856598315445407221523031232784906142081471716949746999621690389,571203542524761871618168075084015006866213186138420793043727416233460262864066234761951526358681175303190,571203542524761871618168075078589240386161865160311684331133506336168538252248318393929838915286701548568,38483200975586846455017995038474978842536160874658865571643425654389663117410309345475180851401363082769607009305,4697656369090191217650579361653758072629357791267652697780484109187894098711742285585040755243506164339680282,4679299420362849231924179741637144714437757758707052149596401114095843398670871695492647870828776446968833051,30830530399284352993549892046988738,8511596061657441118815620442108342906931751281221842064702333533187379654571566448840961452778987,249914984556357215335738295025910195692,8511596061657441118815622540481875146695839809222899884520648465564979525693276574523067541333485,69726994937097757645137457648065761257918928568269786722407536002496317435035809869555072305986610670,21073691125901105815344396728157906746417837592205854574722615007445908068013724219124587719292843288669896130465044648535551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1142007673639601430872599649785125297681867092083250982658904192896768159685691694003830085551137279021219804684125238258258215094502008249564968285518487790686114679775752548310363224208970353450364935465467433997490914683881326603181628215996093829346239515186916502423087487632294770457115120983663599475448237987457264974803601740040696587905291239020903902909162539155136385915982390600757224604866706173049920032124544111274824611389895461120924677943820131507306029503957449988535862870454857146105286523591306551789599675338747425917020984385784783229296174902320886178448284835541282793953229324947103873179260012844055609806656182516050575933997863299528058703555472237263943019346896735616377838028526271484593324334605582043616378441905776425956941487258056758508883728060977680487753936961046840064830362861339708810154508414699697520116392401032687316462888870419989856299522206786995603720083024821573774975680846563200666419729097445645135714581909500239904646514803569792716930086477861341300029242567967253055872208792412384700380588255762866172891146211444178331386106492294470481740434571068463500265259638579006127438665267106955337028738915356560984807318071752108406585456963996279432567027131282070719723717538484299531884528828370280121864717865038842973931892018113279798860323302214935460663714346831582762493103279601271124959822013394617251323322707097817791581300002467326768769712365568533525203584712724365561881063845428524900324454683486950627204976895362523431543439312848395238783009567018627748367542049746419977776494712403842798720036621871498979589195826286388191323926861819763959539660079969678131439392871547909414382473301230246954296068362580691912115153038479474499114231628965095178481444378502284188567444206177284903660262564268328024179058821966778012429732590347153747110503517452117834990957307109436410493446725795445669642250130603813252949077094871626759684655276278317691492701976546832891789062971917157661432631062128130039283855722997586296714286904997467164548671936986600942394999770395510826942260566975319904981104289312815537740081435251501043635675891684327403853910194385195276544613743351850222848788286435770811003571255777258749936063577723347333914884081461923785046958229807990960873097367718385918643282507710526555224059940528292338937650717825913034905413205971888197799824830793523553955265424369475428510451955699025318477863536801037069511196547923160826346265155083217424748666758020685781134607638218199771750166606633246992212339020993465324192026394412086065514571869117288616350339284308301905872793968006621658791696941122913264843454389024076299855770043030165540224811120907902058964110761875255471017935234100300000664996935296768790179471014984171274696313848321288812284258297401860278022135267034216884036464011851636577466713886673540552589103975144370147610500687176597577718800324760466594)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69726994937104720352950383064474011794609310753241964744666859059208900293118304957501076419458999831,1039013191120293105324172417249553577506317295071025642663859073875412552538124017648737035807,220049293773765150145029664,124408396555861307141941293810388294745043867483987981926956204967574885819336473531460982746119415331,1039013191120359804284101107101099843951879578831303949872725776700011397120521088031664645668,571203542524704830630666021740615692352897630138209405155727031584413233073044659338037032699365957936678,69726994937097757645137457648065761257918928568263795661419135974175808538054595099697952334909908520,674797688934107065143397567384412612209079597815962874886457429428843561263269809197960096666406494482880531170338345,8511596061657441118791194223149547940782766036578270583846975767776968579592397342289082231924266,69726994937097757645137470313046674064801343252815714915714432612972113114424091809210224006691661355,8511596061657441118791193560554925536778962444672087059312835412194312967718894786006802617181740,8511596061657441118797527928165012251396818314814234579100260098083373300724365546349545755092526,571203542524761869131369597356959787623330739526306621023937222270593904340749088933211627456559742821935,69726994937104720717223060481328578186967921453739605551686080970491005625095917110787225888615409200,8511596061657441118809288062228177177494524742979179444741607830900977412046404115953024457877041,571203542524761869131369597349721346294035422776669779785733216979932294575282275581971347075987543270963,38332820851612460907922880443430766260120599469964558244619507285901218524671381924057956008759239517511485498934,154208865999145605657357600560555238970,126832664931684546421399049409305732862853365434232832783444933530136418474344431819695678,162265247486173461559263739771610769147804859948158930642195327104712948807452808704267409771225211350329878615480393076578243491283177940546,69726994937104720352950364969972338542967389840284904444590633175378236926873704011837795237902788207,571203542524761869131369538064171104621439473690558175188310909413037981648512745231263526609405075367572,69726994937104720352950401156987955125264845686208372352152461132643842000541347135860724697609119448,77751518871072202687408557229710787474966611621629210931473300051961033138661067399128596988798002286858318979311352986328556826541650627224700740282086,69726994937104720352950364969972338519929120785208978704340943029499684639753739748479993122729862891,314022468416409279757704281411852711489907281911802343417590224199619651882803008868577272994576489421272784606177009,571203542524704830629512562084952040019872666854286292484527728243622353477101078813196187798781009438454,52912646604149277807146514917341020821974721254459170044173312575762459904808837517857313310832723504838100494282,4679299420362849252296032871154945368409588280548439534801071395974083323794777553595280990405250598511421406,39042667574561060197188823306818511687490178211104780359568306687117536225650145107619414934844853103980056187367722004780057424332818391872842480625772680684423169497160659271449326122902428934058649599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1168329050669797594553790167513391488630962984210569635556894199630219343545459977783011079170523337211492539001699664898414576170264243451731905266465692289505012922316702806587146675876990378979629397085033634723183779457178702043456853516185303131299779237601675633789314855154082971119363912960226972153936447745253699657563640784881179060535388811644820633118594526816454963195094562071260667163220220054571509534750288194930661930713183534130440521663867029862263238083807957055041607831230905560033323052923053880909774609007335025181398791495391488238609705986054922646955342985505714074952297472231263522701685566772789048176639245203516056145515925836970892177543156205253297650598441234406171133960637124852691142919521587251601212476209650678944189242337943922717438627496889623524760492357713543091881458556030809956179517111369703922157900482542126208741353590902678879110160598158538923355713313668586999994076629965591256978549816080109670187067075160840172474030140236591305940817447735593940999501978370149959267056581036247334107359545503768093712418506615905106311988199838882309725611197498206614712671269522490736778967694622948265740724005214046532947036630734159938264949246491409229412911478139080612576314234283929594040922257210204923035229694782905483493182026945845302179897662916520838924659868374769610692630013582287712326055202356646778644496215580319573849731479164266725901435959755016587653859294662527900059673526601335033439147753449678765696180191637669646735449288292808246697247089008829244703770223224544032220389839212167943235397453178803386410607659539011490602472156447252834058042753341858390799061894875804141518159086879130491897179204246722456029368859521365966403083068049805485237541668865486234143871813985936905095730092350438440940467337449943100462617575684026538477384045758503162540102602635482675552405256681609290316935533993896336665493168898940383197048460455121209635372993815659271186278973909349306686664970827039178143879664584529356936743306301825775673758186938452930552536504081340199983845002225931904103178425181967354088527298085997124272676166533065689238832502990782755545651304508764513461575823494970264725657944085183326178061391866188849684028829652739148084110127546241299385321993505815211030693966391000992484667070909027935742395340034720425486054674292061194533844579963286491222879165716693749433465995373774565656459674635580609517385214840192896855359978242150245688376082946070758239616253750240727959162224823742006971894032633051365486021790358814559527773323776266125415115267438912360525311448559570148051109675424832646193677896050043183868758575415072905494676970793423932120335210059496402666673692992933385112991027624925311579929268201356275520090958090671159210928758902897609637956817030461838740752419444455257697398511352917494279776453778871875675475068110224959836653840)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8337745602109650680704092812631174513895288694551332628607,8511596061658291058709761348873576479483535252100705408244744022155723208118045990996364062992573,8511596061657441118791195106573080328568860039500404464207016850720399740194948783532239147346114,6972925703717403096091504859130108168386999397327458523177228940368673120686162083294222407872962876087052489,1191613929833528937774204430720060421721973323457401816364282587212704043397173210816116822624753884932299,19808617908161368055759109009343296187023153784229428907809199745418910500265850617770037848371007231416147366841248030021674498743445708,159517501897453104243448244094044121296,7780118508980847272214534050194458621333306506891907448042866949442477190675914516452485236837042919233923284,8511596061657441118823762073382841701922471116105265433223266579146481406103542043079296849914070,69726994937100741767059086678381113639775210521817682320479945686489033704707756020463430083893373143,502413911824881218589676746571448204298948182132225114437296651946495138072719383468038176597961703338063929425373404,8367254154674305599558758421742399226960225937082886046535107533074977420055454696926755192321776739604867294,63734730825571101020867692726806937550183330032392602120513591865246830383460471536543893906165903472800420702431,502413911824881218589676754719592231053706433497515994999658920552261653887137919118837794730484716190644854316968161,7780118508980847292586388272315297279600019823631872966180962331988901747052813163537851880148208991877572834,8511596061657441118827383226684747816038649232168313732324032394471301419109458398400809122506979,8511596061658291058709765324522115046280973962355357767413982021234963525300934775875238296135911,8511596061658291058709761349062299401581931120346647065673282148048921266313197857299078167242984,69726994937104720656514657599605882465274018228581097334530338511090646090929802942239230345915508969,63734730825571100853981467912607479507468774231038950995725069449311034835450011536616962151837874054428878809322,63734730825571100853981467912546785929592976592616615747970026155999521083884812705327683024310838647599617124588,82523071487761766677097313184063286921281119941458609914705571176345629608476711789241671460799923446903841335533,126832664931676404458557580698136797049610165718482341443273134969437390338106185005410542,8367254154674305579186906142297825492971026809626119644975678092424147053263207480287804836352124959909325040,63734730825571101020867692726806989425039308350048152282049386822177117533904124828807234213714287463580708219121,314022468416411521416491153308334983884811958657289839084607185390372375874573700539233324812373865082987120192235762,7780118508980847292586388272293067912785298819823474385359771770512274379415157206128534249194938062189209843,69726994937104720656514657601483157471601051578763350929069689434157347731360148085243436934788917492,949721497678326085520799349680432502580556241781437143634804934398559538982916001371759688287933772867829,8511596061657441118831003496320478725529965408747335972362962908975999562354649569507257700428022,8511596061657441118809288062228177180306813445991377411080681335036542899753056555217818732308731,69726994937097757645478402029279738192555693714539288337802610708368752705929892049885593249154967807,69726994937097757645137470313046674041761868847081035967773945355681766434322463410798088272075663621,571203542524725202483795628494927693490203458259749589945251442530315012950997329649432559875909274937607,69726994937104720352950364970524505223821338552489127917827635691663803321645181183050644861231409416,57121234912479986951504092291958293084356021999841113172874540637977080876483930225830655873449325461244238473481,19472351305841443389092801355327879,8511596061657441118799337179559345319762600314467193293999540945729339413780915669092138697730490,18418250380649432011517205115316669,571203542524704830628966149393784642750606222585926789756103519419504441836712371444904307905532589615551,69726994937097757645204170174950156836456952721039321724462169126911523691838083947885427349698750933,69726994937097757645278277112062039201528038151444881985220642071722206062426866923062682710538562008,38332820851612460907922876463691281932771388768254510512590108771031097572795179863859582332125462957846702434800,1292750859899490240821958816511055936803345282985926759652544415773525828899863955997163725631289097878658885010224820324554012921246564659341823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 905863588268807566716556690162044150089277525539692364920009283819263569239572155698607471745361692963953161075353236546087917159758043879171390316148640774452686919750299844440073745130233168914077326227901179683061752805188878813099425122780077270696810814379736848520081898406950956887098542281771111701028599009278848829481637147518182994799419314707383351042113892887693364951062953839086699726727509118475200708331622381072320827877721156451292337207819138702768805070901585188948101377835926346835466907384784864933850846302231047372932119306028037784687573978788921532884931044903571148688084942494102641706166532775691426816047134762140212771518335936076586925557165347256888204707585517526120525687602225823753516195313583406761743916054643106736830361856624641763246186907447091296122130743595816323862060294701771093765779868425320068475536225350599322872234644538750628225179216848355740973520906737977030531356584168111452765482258371593066229231662175728600216223657857166267278828723858294508076064821805444533705791479557136494647479739952387718801931289651175988130191930415243248397722718672781013386003190708783120322577515178951863645950462591143687738065561598549497240207190199956117294206695124328178392228066778279367575681082160696973143348876835155111307578144688781744104413256321577659930952558529989730323903856862812927661225755072660687647656889274815805214796528274110463261045163680956876517661148264582455564096494434858565670802917566360631286268558174064718635451328316293841168568532777907141621548017903183210394434353939072897481167613030619181834051861067312965642433353019417118417890047518740180364453584305940894234282587253816370223930074515656240422534509173078473957874702980710978724643814659845104748040247437582115365531070004670043762849168997897497931734098267683315064244511676382601773378819959379571484127618308600074055551165747427429208518354169713957328431903248644142055468074473944371832609707817982483824068568083513939102443159990876019211501773728418337824997068528822701662632732271081825820494358405180341888593960509547336733753523660370714247388104337447614977300008151045815490781301579553922943963706567110511468065740301101517169737464730612695922582189274900604612013483781527806152539271556073524026365734719107296846001446916800079088398963464504187726027629527302552039173435535961262383636680859298980269275509034425137018909066503683457092786000372507453558045131741147937861864695666798920390703284398167046225462584659830020402458929124118513892035549193285061642969280355081928159910496559143641916727264465475905419843899237758433671400972416756889952052098099170108981320822299344920430085079016184370442820529826550404608345208938773287275955524908959650570229387042833009643222237411675424062721493874079711655434619935604639841919445602609895985461637010302640679933502783710521290553568093552134071690101046021299922643408839193444728129746180804397721711339314843264491233080312839339098770829950775553335837551866102751726191072263169268938890897505203085885206556085709)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126832664931676404458153151878042556305297564118998335582399042276254814708794100333783902]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 351 s13 10752 (Replay.Compact.unpack 351 10752 148202669151543125980141009694493008901017727521140196988393861919153881689529462360558186738082504706499751825946063273677092359661580133120135344672292435754492205511841873223466761505406394954139818262946920644121244305613416564717449919215611418817990191692445417158906164863666615330390380259174441883944886117631382604663378364681008946227441531481862490080927707509116397752965960746676082942186541324757322807606407560940823451034331801202580020695846307797096988441350538651048156507612805616546962047546917611010514144674866577152231487958108526521391697141260428088759250675869065721410441063940939622113867440764394495252288422396545599461773966087156430616444580656303333300411723238469678964128379988295535256386378018769558675791028173187886315277881730215672821306660794374217065264173214390148743199099330218100056120055666266670794363030837546224463371386157702991664421961821703710720820550834113712002941360277286137973846757496713769568428877154157061803055898554556550023795734996792919991695239936049662809663642071830279477545838567633466873101366381393077254752214590365817835971447497347006423109036023571657450400361913262924648558648922323328129387257264973999115866309819925293255132991717585940905094838341825101581819130790581268340827987758126841347982725861129548783865762748378851484877622512964469092144795070425004842997956906478895101761500420348132961439070939395137571715628209519903018848582372264364183263383690779795177453307995726347680094718144863244534082278395542483696692140000306044123424865372077415124530990588476601337931261695602959507178940824095138395819059562542495816322224906972550972278776514403769721777099722819397863222062651185934592935501262950196214290693533645034343958781169272160315008872405256238529393407647774121912174088506279076698340159291324231895609517345611383677482364043549738441415169603050050067732257781665493248431316077177064654944)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180070737276895521227318064103367294060756007630667784 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 11102
  rw [show get s14 11102 = 61966860498547015211501180070737276895521227318064103367294060756007630667784 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180070737276895521227318064103367294060756007630667784)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180070737276895521227318064103367294060756007630667784 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180070737276895521227318064103367294060756007630667784 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b112 b113 b124 b125 b127
