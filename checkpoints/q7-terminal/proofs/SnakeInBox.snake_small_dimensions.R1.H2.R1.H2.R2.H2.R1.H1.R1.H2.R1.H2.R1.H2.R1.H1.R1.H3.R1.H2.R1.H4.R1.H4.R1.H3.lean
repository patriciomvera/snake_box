import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4276487) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 44535120011273) (leaf 48933166587913)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 663578176264681548157429039108) (leaf 4243725)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530540958600925356526526474) (leaf 668530540958600917659877982214)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 44535522664463) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 18143082831885) (.fork (leaf 79716807745551) (leaf 79720028971023)))) (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 4342037) (leaf 17044108140551)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))) (.fork (.fork (leaf 48934106112023) (leaf 4260119)) (.fork (leaf 4325655) (.fork (leaf 4342039) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 4374809)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 85214231748619)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 51129505521691) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 17044242358287)) (.fork (leaf 34636696870927) (.fork (leaf 708149458509379421723259224078) (leaf 4210975)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 54428308889603) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 723006552590849304252500951044))))) (.fork (.fork (.fork (leaf 4243749) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))) (.fork (.fork (leaf 4210987) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4309293) (leaf 96214717030447))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4374831) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605713))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4358451) (leaf 4374835)))) (.fork (.fork (leaf 64324987412501) (leaf 99513654485013)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 100613300412471) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 70926620696633) (leaf 67623924883483)))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 70927023349823)) (.fork (leaf 35738356260921) (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287557) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4211015) (leaf 4391239))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 48933703852101) (.fork (leaf 57729796874249) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62127843434513)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 831958574674898568059919368208)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4243795) (.fork (leaf 46734814781461) (leaf 117104230178885))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 117105840791621)) (.fork (leaf 117103693176853) (.fork (leaf 117105840791573) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)) (.fork (leaf 68727329235029) (.fork (leaf 4243797) (leaf 47834326425623)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 10, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 51133398278171) (leaf 67626206978075)) (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 861672762837928402911926779932)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 861672761804897222335639683100) (leaf 4243805)) (.fork (leaf 4342109) (.fork (leaf 69825364451407) (leaf 69825364418639)))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328209031237)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4276581) (leaf 4391269))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 62129454227529) (leaf 66527500738633)))) (.fork (.fork (leaf 66528037642313) (leaf 67627415068771)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 65428660183123) (leaf 68727597867123)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 921101138278652443468940214324) (leaf 4243829)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 69826975260759)) (.fork (leaf 69826975162455) (.fork (leaf 70927023808631) (leaf 66528440393833)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068411))) (.fork (leaf 137997098901619) (.fork (leaf 68727732002875) (leaf 137997098901595))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743041) (.fork (leaf 70926889590849) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 4571525))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (leaf 131405532487823) (.fork (leaf 4489615) (leaf 79724190736521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417992845) (leaf 88520417992841)) (.fork (leaf 114908697059465) (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 118209782145159) (leaf 87421711769627))))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 120407060602907)) (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 103914654638235) (leaf 121506840682651)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)) (.fork (leaf 4522397) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076303)) (.fork (leaf 123705863954577) (.fork (leaf 123705863938193) (leaf 1030024147065341137164166103072))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4538785)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 100617059360903) (.fork (leaf 101717107876007) (leaf 105015642808487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4440491))))) (.fork (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384971407)))) (.fork (.fork (leaf 96218744217647) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163315) (leaf 1074605100974796305447552958514)))) (.fork (.fork (leaf 101717107974323) (leaf 4571571)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015777091735) (leaf 135801968418983)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 136905775063223) (leaf 4456887))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614280873) (leaf 138001528610971)) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021037)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 1099366924296454412649131900988) (leaf 4555197)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 1104319288916514748262167855166)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90, 78, 126, 30] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 128106595131529) (leaf 120410416455883)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199)))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4587983) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 120410953392339) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 123709890961621) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 4473303)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 1168690358493065901385463300184)))) (.fork (.fork (leaf 141303956119769) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 121510733373595) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997)))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 141304224555229)))) (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4522463) (.fork (leaf 4587999) (leaf 123709890961617)))) (.fork (.fork (leaf 123709890961569) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (leaf 130307900334283)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 131407411798191) (leaf 131407143362735)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4588015) (leaf 132507192107241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 133605898215603)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4522485)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 136905775308983) (leaf 136905775554777))) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224686305) (leaf 141303956250849))))) (.fork (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4522497)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 99515533533201))) (.fork (leaf 117107719839761) (.fork (leaf 137998441078801) (leaf 138003138699351))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 1138755)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 9664225296) (leaf 112159850332176)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 1335363)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 16107462768)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 13691805772) (leaf 13825065027))))) :=
  ⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16643981379)))) (.fork (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 113263388508236))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956))))) :=
  ⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (leaf 2482187)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2744331)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3940491)))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 4169867) (.fork (leaf 20737818640) (leaf 21543125008)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 30938365968)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2629779) (leaf 2744467)) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3137683)))) (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3776659)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 38 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))))) :=
  ⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695331) (leaf 2744355)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3481635))) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3530915))))) :=
  ⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 3793059) (leaf 3940515)))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 29327999022) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 38 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 18859065396) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 26912129076) (leaf 28522741812))))) (.fork (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 34159886388) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2793539)))) (.fork (.fork (leaf 2809923) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940419)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155)))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20738310220))))) :=
  ⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 26912325708)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 33891647564))))) :=
  ⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩,⟨(endpointC h 37 0 47 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 20335673422) (.fork (leaf 20738326606) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 29328261198) (.fork (leaf 30938873934) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 21543682132) (leaf 22080553044)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30938923092) (.fork (leaf 18322473046) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 24764923990)) (.fork (leaf 26912407638) (.fork (leaf 30938939478) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 22483435632)) (.fork (leaf 25302007920) (.fork (leaf 26912620656) (leaf 27717927024)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 30939152496) (.fork (leaf 32281329776) (leaf 33355071600)))) (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 18859622520) (.fork (leaf 20336017528) (leaf 20738670712))))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22886154360) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 41 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 20336050300) (leaf 20738703484)))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 24765235324))))) :=
  ⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28523331708) (.fork (leaf 28791767164) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30939250812))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4276487) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 44535120011273) (leaf 48933166587913)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 663578176264681548157429039108) (leaf 4243725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530540958600925356526526474) (leaf 668530540958600917659877982214)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 44535522664463) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 18143082831885) (.fork (leaf 79716807745551) (leaf 79720028971023)))) (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 4342037) (leaf 17044108140551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))) (.fork (.fork (leaf 48934106112023) (leaf 4260119)) (.fork (leaf 4325655) (.fork (leaf 4342039) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 4374809)))))) (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 85214231748619)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 51129505521691) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 17044242358287)) (.fork (leaf 34636696870927) (.fork (leaf 708149458509379421723259224078) (leaf 4210975)))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 54428308889603) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 723006552590849304252500951044))))) (.fork (.fork (.fork (leaf 4243749) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))) (.fork (.fork (leaf 4210987) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))))) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4309293) (leaf 96214717030447))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4374831) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605713))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4358451) (leaf 4374835)))) (.fork (.fork (leaf 64324987412501) (leaf 99513654485013)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 100613300412471) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 70926620696633) (leaf 67623924883483)))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 70927023349823)) (.fork (leaf 35738356260921) (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)))))) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4211015) (leaf 4391239))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 48933703852101) (.fork (leaf 57729796874249) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62127843434513)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 831958574674898568059919368208)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4243795) (.fork (leaf 46734814781461) (leaf 117104230178885))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 117105840791621)) (.fork (leaf 117103693176853) (.fork (leaf 117105840791573) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)) (.fork (leaf 68727329235029) (.fork (leaf 4243797) (leaf 47834326425623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 51133398278171) (leaf 67626206978075)) (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 861672762837928402911926779932)))))) (.fork (.fork (.fork (.fork (leaf 861672761804897222335639683100) (leaf 4243805)) (.fork (leaf 4342109) (.fork (leaf 69825364451407) (leaf 69825364418639)))) (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328209031237)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4276581) (leaf 4391269))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 62129454227529) (leaf 66527500738633)))) (.fork (.fork (leaf 66528037642313) (leaf 67627415068771)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 65428660183123) (leaf 68727597867123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 921101138278652443468940214324) (leaf 4243829)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 69826975260759)) (.fork (leaf 69826975162455) (.fork (leaf 70927023808631) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068411))) (.fork (leaf 137997098901619) (.fork (leaf 68727732002875) (leaf 137997098901595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743041) (.fork (leaf 70926889590849) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 4571525))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (leaf 131405532487823) (.fork (leaf 4489615) (leaf 79724190736521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88520417992845) (leaf 88520417992841)) (.fork (leaf 114908697059465) (.fork (leaf 79724190703633) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 118209782145159) (leaf 87421711769627))))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 120407060602907)) (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 103914654638235) (leaf 121506840682651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)) (.fork (leaf 4522397) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076303)) (.fork (leaf 123705863954577) (.fork (leaf 123705863938193) (leaf 1030024147065341137164166103072))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4538785)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 100617059360903) (.fork (leaf 101717107876007) (leaf 105015642808487))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4440491))))) (.fork (.fork (.fork (leaf 4489643) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384971407)))) (.fork (.fork (leaf 96218744217647) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163315) (leaf 1074605100974796305447552958514)))) (.fork (.fork (leaf 101717107974323) (leaf 4571571)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))))) (.fork (.fork (.fork (leaf 105015777091735) (leaf 135801968418983)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 136905775063223) (leaf 4456887))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614280873) (leaf 138001528610971)) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021037)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 1099366924296454412649131900988) (leaf 4555197)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 1104319288916514748262167855166)))))) (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 128106595131529) (leaf 120410416455883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199)))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4587983) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 120410953392339) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 123709890961621) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 1168690358493065901385463300184)))) (.fork (.fork (leaf 141303956119769) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 121510733373595) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997)))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 141304224555229)))) (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4522463) (.fork (leaf 4587999) (leaf 123709890961617)))) (.fork (.fork (leaf 123709890961569) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4588001) (leaf 129208120270947)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (leaf 130307900334283)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 131407411798191) (leaf 131407143362735)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4588015) (leaf 132507192107241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 133605898215603)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4522485)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 136905775308983) (leaf 136905775554777))) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224686305) (leaf 141303956250849))))) (.fork (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4522497)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 99515533533201))) (.fork (leaf 117107719839761) (.fork (leaf 137998441078801) (leaf 138003138699351)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 1138755)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 9664225296) (leaf 112159850332176)))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 16107462768)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16643981379)))) (.fork (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 113263388508236))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (leaf 2482187)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2744331)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3481611)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3940491)))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 4169867) (.fork (leaf 20737818640) (leaf 21543125008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 30938365968)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2629779) (leaf 2744467)) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3137683)))) (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3776659)))))) (.fork (.fork (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))))) (.fork (.fork (.fork (leaf 2695331) (leaf 2744355)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3481635))) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3530915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 3793059) (leaf 3940515)))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 29327999022) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))))) (.fork (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 18859065396) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 24764645428)) (.fork (leaf 25301516340) (.fork (leaf 26912129076) (leaf 28522741812))))) (.fork (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 34159886388) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2629699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2793539)))) (.fork (.fork (leaf 2809923) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940419)))))) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155)))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20738310220))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 26912325708)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 33891647564)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 20335673422) (.fork (leaf 20738326606) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 28925608014)) (.fork (leaf 29328261198) (.fork (leaf 30938873934) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (.fork (leaf 21543682132) (leaf 22080553044)))))) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30938923092) (.fork (leaf 18322473046) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 24764923990)) (.fork (leaf 26912407638) (.fork (leaf 30938939478) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 22483435632)) (.fork (leaf 25302007920) (.fork (leaf 26912620656) (leaf 27717927024))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 29328539760)) (.fork (leaf 30939152496) (.fork (leaf 32281329776) (leaf 33355071600)))) (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 18859622520) (.fork (leaf 20336017528) (leaf 20738670712))))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22886154360) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 33355137144)))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 20336050300) (leaf 20738703484)))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28523331708) (.fork (leaf 28791767164) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30939250812))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,304684727966685084236812293,29856974738307892275596510602104839,249914984625692740376979467474434691088,244597423605448176702958263867608043545,244597423605448176703030374238472605724,29858083935002714665165517558812703,249914984625695158228834904699001540641,337644682622688423273183280481670402082,1644360053834124907879560590187592116539428,20771693305280312827445610525757479,186104251986542214890497141950568992809,186104251986539797038821883895200616490,43974660955555465882030788471492651,204715715923834479875035254791665913902,22717804197570936019325552790081584,2795589178279578608743152335584827031729545696354209435700,38944762041267400733681391961641015,252573765135816230549585931142220648504,2341300876828104719811335405163223560130617,180786690887057399296261375476134842427,4536095224758256227553485590588,329669314529127012267222960764056244290,40161567950068951842328705229721669,334986226631124635566015799560618381382,1644360053834124851059899494347431228936263,13470597561010530488816491844017154292746227784,38944762046103104174287087970193492,43567269502090665129625028923592790,4753999269073820604872522731608,3169205089899514502266808701019,140940972125,145237708894,143085244511,110339657825,3644650234838908657026756776034,281815159004971260743622292214492958820,3644650234838908665822849798245,337644682622678749505226878858565652583,147387617384,111951057002,42269670743487100654289191162679404,29856974738307892383682901658996845,2308629782568823610469485178274284269998190,2951377208353343733151826251887,149531234416,129667010673,146314006642,139865002099,136650199161,212692057483959033993285391561339703418,310729357443093595971653756,3347527697054309484932488564861,304676315621011081083162750,129667797120,146311647361,146312695938,334985983202574757716887362800646361219,281811264772426257750606996552715341957,3644632100508856551023087980678,1287211731688800043706501192404475069912759643485245576,42918648374063510722972253082226826,30506011848043778176203174583111821,304675872088281061843701902,47375869029320258097295,8028965252845045479524341615520331845220307090,212692057929625910616795628322530791579,329668097554835392535778668967513034908,6154882267793533346930356730734165266135311712500276596895,2206991148294064896001969964121238533673771585601999573152,413071464484526503043768691292736314138119587074384075086287900916,165503733912548318768011936215374139642,157527554463181638037748250011839009022,25962752021863400093065534578921768,25962752094399687139706233443356969,3383843588845484680936593279264168197518898032829935222894711238594973,265862232723678548598829126245079847327,20528264717921630841987060077302181,204715715834702797636837746145349112234,413066843507794296052729673199852744171405146663238727350417658300,186099059659935641976475227023529480637,25962722379003041012121119165551060,413066843507782321969190556688548236059807004923519070316174021102,1001912926289301271687218579865658470371825,281815159004983351034998308820271501810,1860309398155609294647149881584250732646584624050258630471314710297922496147263993,329669314608361220000863099292069925370,816234544059257258210987019744445454468365338955397071699813863935]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 32198867279799267153553578832132868984949397015227853251621844986388270561211610164174400146319905342917496289764413882912111290645072105773714713024221427558197792947803315024132007171226845764078605121111930682200668154761347601301535534360646188752731746072480123836055926080337742907856537201491137280530161447427336850089097788233327837899939605317756868068084817834197976324755854474396061511626969020151020835259921838327928390676409340136130968496004912967045024433922658869728570995566393971225351837305606252243335265000504816731774319069750499814085034636913267845272587389015351417488960390042716475909703654002849641363931535664190385706988311219407837603614494341488038154791415034345066845040489187979320355985538536536167872602490129922585360837454957066251846087432236367578418949377193479725362435309294084647311300778722592517497170945830441700555930861400573124038545046390630317439331178211168646298371429502944482444643547417934829107934109160387406341426842203149571912903466792444409158242600063197389078379546009285956354577345560943797108141094631595003166726678602023503275392069929899598326058673890495279051521314389032413664044356172568292288041984925753810283843552410819463137465691388530890445884545198431648827731143872495231400978279655522278620917479425138898996274937423273391349573930834993901197819215967292515204131816905855685152478207632120871214205628602549260321282621281878174923084019541546539112593570780343732891091078361961370298938115616466775706996772890551009082095408436587514387048693021913709714898056338392446162113667955404912999954773941605666049116184001593745295931440924338843282450418533667723083100407245155383762923752656467869051115344684444581847210281028754100422598430446536972051086241943733759998845000709228686956914021510776196854046418423804395398806286549046170590776598251717549606773174885632602658189546441202917777101435580886201393118657370930117109266110742891147889021582944626903576315962684680261694389201488678824341510170394028318577848238665288845798041126705159588425244632031986043310314501243977404791418865971988845474958057895479661995667635460985610417222381766704427099747034020139991816517210685913911828337134257621522789610444065869132454298655218072743978706044637916838612101882754890001262392065844586131212641080625458252162121328801962713666940530480153885871252380936007067889337931733764854654446131077538216303091716625128262502154767289069353035694200760466605591777170323132124107456098568699106912498596155867325321050477229054070033894277430599998442167607823135662352829813542095313231526301906664062077830230985552885601984251160932879411583985863540590784212917986157184831150880089861454561399280876162965231218866090450965217161482113297603602911639803964237807268050462429724688722041516482356696038768040714329200449825522937259208795733989247294097232218909917039198842105806589068125885747932219495016435172032476073317903794762541116006815138116032007118289574095212182532450483849054507234046069668836617960947778381190573105301789800024180652510978011862060808795665490885076205465156341918574060528761597877780499201333345303249379883181339557251578136685415477533243315105403583768181876761115827960554877252161197574990)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34401264525765547754731697400451685,265862476172014914599720371987679810152,43162096766047774152942870219264617,2308641084901010426155525582032168899842666,751328401830199965595201289394025873053751355124290155,34887626399937359663897861271523948,43242750948432238402841872903017070,40242836255903469238386607994999409,285803329997958015855437189731939979893,41216362200273177273388948142854776,3723878398533908730527130325633,204715715329584574506237204186199102084,265862476172014914599720371986606068357,265862395022569459364472591800288678540,32454242362093741088905258800255631,2341300877963929563555027474510490168103568,22717804197572706780649241734025878,25962752089563983969351706162401945,289791500535351403257753963260164870812,4660951429794257004886187111263279378408947112056880145527672809156072084281222552540026081162068153808491166,4912455596463784758257670165152,148459852449,37321971159045143031472553543996067,568963797014870003817849853623510576017817960606880751850709165201762810058040255199494691341538146685605,149533594282,337644439194159096572332202881644892843,34887794776707811614253449079100079,25962752089563983807211123655054002,1481023850744702943302068360190755915174579,7405832655303098032860190200639126858159774909499028279988,3961659608259324773984574608056,42594189297145527381072347183256250,281815565128544398711162796566763541180,35374632025900666463176820036080318,200934009304173530858575412779088788979938898820462668255761674188694550486100361517765311,4912455596463820795857493037760,2269384412978142290908331613141976300369272210975935991419324023865514850132791932140877812421,44542568424457712653901311507501767,1644360053834124851059899494347431228150472,41945152189828673927506035142103757,372204367044940739490769006057225261778,312791456391268754681830207451501694117983441305238283127104751359139171723269180494846942905838413445292448314856148,40242687689799242288995239051301591,34400779250852148744550678072136409,200727545010068633427437175704557556443,2236791837356790513528036482127426249792448716677281011409145776675844749336578544841943454429,11280364530980378038400388012060403033425221266563219854050,30830530399284353119650679734309604,305741587804222453912633502745214980838,69453588502782796694643507422510053968706639639961167720290534699993413341465502235529128905160823529,2911758290802529200292499755755,2373977959347879584934389398718513078211310,4476666848432088471460024292080,1644360053834689409746400777396955475514097,2674044785497858175912212894450,148460835571,5031294213457524220588436394740,1699014339604486208464514971015099764383061907075192770104756355905701055235195729237039158011,265862475865002157194043504385235358463,2373971972710146969380657711216042335408897,38944454997077333451023074685096706,380176407275923842260080016913644009504578146004177667,289791419692923541869961864077247124229,30506011845625926320801136804270854,30506011848043778158188776342065930,32453915510862602248077773164024588,10544838503802665154547823053070619421558557720623975764753,25962752096817538833002882751959828,42837340469862738669863241236419355,43486615319706200879726026239841056,2232717765404121563066847741378356842578546626215668067771425153636548955773189946257089270565,2249014053214797451756995306885631867866958373364995557776514277231384006171296639906556449574,44461359499843887198057040104985385,45110574877782166543615122707714859,45110475893359959425771834543510316,45434994447018386152554990564086573,138791064366,138792375087,138790015792,138790802226,138791850803,138792112948,138792244021,138793685814,41944676733798531495709248820712247,41944914447302065171209562179834680,5120248157181329974775091893049,139867362106,139865985852,139866051389,139866313534,139867099967,42269195287456958222492404841288512,42269928198736575439057253054944065,42270165912241880110081633341805378,145238627140,145238758213,145239282502,2204199261735438736147741351112876199215625222378626031398967529486174648540365157543009096519,2204199261735438757859089501740625548323826068704344960262519187345587617576503232370521707336,43893452030941640426186517068976969,146312172364,146312434509,2220495549546114624837888916620151224504036969527953521404056653081009698938471851192476275534,44218049870799285927118155486925647,44217970584600067152969673089553232,140937827154,140939400019,42593713841115384949275560861864789,142011306838,142013141847,142014452568,42918232394773811676058716882441049,42918707850803954107855503203832666,143085310811,143087145820,143086883677,143085048670,143084983135,143085179744,143086752609,143087539042,43242988661935772078342186262139747,144159773540,144159052645,144159904614,144158790503,144160363368,147385389929,147386504042,147386438507,147384996716,147386569581,147385914222,147384341360,147385455473,147386372978,147387093875,148457952116,148461097845,148458738550,148459918199,2253088125167466402218184047634701275080860463826608501414234900270679799734685238491410633592,149531693945,149534315386,149532218235,149533397885,149533660030,150605435775,150606222208,150605960065,150606549892,2285680700788818179598479178649251325657683958125263481424413147460349900530898625790344991621,2285680700788818201309827329277000674765884804450982410287964805319762869567036700617857602438,42269848960903835281478738002482055,42594387324021037397513925176824712,41945587930209488362755018442871689,43487744333112172858460556668048266,42595318310551499359806877611463563,44542112777886345611356556604085132,45191149885203199064922868645237645,45515668438861625791706024665813902,43893095480028267547037878207058831,44785739406633699313910045381366672,44217831937731452542039522345358225,159525209876696388606557190382930498450,43812342201985809133755960339600275,44461379309302662587322272380752788,19148456740462739700920832449975189,45110416416619516040888584421905302,19148456740462739700920826275926935,44217990394058842542234905365320600,45516064608692549449367529447625625,167501875925639862725580610421598851994,45435014256477161523720047385777051,37191878787283050468252,25963197756440607443559670334100381,40242836246231619887554211526120350,14485697026457474869958003336128176340726967951409505224417111981085782592943642785479559459148703,37159692081219635016118158491751328,15553690544417929911155517723298052192915409635722306755805089408768719992021497761480383396615073,29857420399139886651724736125899682,37322020676646271670718814619046819,32291636424574613711617968346076068,3169281252668908119266956415909,3169281252668872081673844429734,4417277155666058993048671425447,3723878398533908730527935632296,3723878398533872701730916668329,3723878398533908756916214698922,5070913132336882697309108835243,3723869935610413541557664486316,3763492480381300689683561190317,3723878398533908756920510714798,3644650234838872628229737812911,2674044787859293618926168249264,2674044787859293621126533813169,2674044787859041417347035501490,216680227991626147812073671582868935603,4753961791930654664802058638260,4753999269073784576075503768501,4912455596463784758257938600886,29856974740725743914825768683082679,3307908780684068547398021354424,3307908778618033211142551573433,3307908780684086572792720855994,4674761433972263605541853205435,2753282622960706511864854680508,2733473164185317259833700914109,4991683760158784831759117456318,4991683760158820860556136420287,4952064842608042356492755145664,3723878398533908756920509666241,3248480404358026903089242706882,3248480404358026903088705835971,3446574990340905884939637887940,3347527697054273456135469601733,3327718239459457803828832244678,3684259481425906158219732587463,5031297842006212819711761978312,3446541139975180761164048896969,4991675297235325671585865274314,4991683760158820886948710454219,4991683760158820886944415486924,4991683760158820886948711502797,4575714142308998702820923478990,215350837716757361802056450171237143503,4753999269073820613670764811216,4753999269073820613670763238353,4575714142308998702820921643986,4575714142308998702819847902163,4575714142308980677426222142420,4753999269073820613668615754709,4912455596463820795851050587094,4912437462133768681051288769495,4892646137688395506226247963608,4120096588261364548656664417241,4833217762395335503453115126746,4734189810298395324043813131227,3169281252668908119269104423900,3644650234838908665829293298653,3644650234838908665829292250078,3307908780684086572791647114207,3307908780684086572792722691040,3248480404358026903089244672993,3248461060364195340917863093218,3248480403177309174984658392035,3248480404357900795702069695460,3644649025913053013600563106789,40242687689799242252902669551703014,281816538773338265745710202053815702503,305740695368295163999969028906449015784,25962722379003041012127721604518889,25962722369331634563314672255538154,29856964829951874714095794441851883,3307929330356966659838521578476,41216391921713714539212265485669357,34401264525766285732600836907078638,30506011848043778176238358955201519,40891843652658051479112226904380400,40891873368057206489992163032306673,244588337076039802588127547318951384050,29856964829951874786206165306414067,568963797115031078192815407667155015275375737134623824851311752350071396174777668143700641682895877739508,40891873363220765035519318435795957,980096303299369373084565040304934219289590,265862475865004575045682733644121641976,568963797315271711184868506890911663630754397226097054157421963911373744640218141687675458653649661367290,3169357424292756897250105365499,30506011848043777960030395153748989,30506011848044368562144912617509887]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 950378273195357569643111057015864861327345828017931941464561734829663402499806497315423868352232949626441539446295990554529621455843156590018499983648780102051863703035029523157153867717406633216213541713486149431212821495815459466100190520914155655353490055138442070863414552798310033422304826598695815846923153731429210789326227463440496269834095094938708914978043746621592414182639706744980304543844578335260697527933857144977889988917283998087153788201514822626477546144742572886872224321082515247550585017441230781115189454135903761221218601051279794946685894605747309082159769026728263558902635727809399749932512149675778491511424364436208284950446727767071051038699107334683256167187134717321439144205379684668945001285843315649397380304215043835527208235974178956446849067808415576841917101023976371027678127047994737043546626126148679301465429183363331875780153258995690822398497765933687629144718907545000178697222042203408024950179660753949834963588846550706512435202972734083896343933964931306006865170559505639843395234955866455611232316098015194160340670962519584867496852895442320139297025141614255181578418606494148221701341329705246661277551430704447756585709293771481140641858417602706605603558311843945971452689709735559315614383035822520375815868353422373858161380169475139246306913659541625536133481126873087825999066518468542909860392490992606427402821647802084337721670991279653718251123695758343009009198713468809968940696243624781241187889545300088094403663365215941656225869748996289707246924509075158986460953597968005964510880526161949668803408710716297967186443987528578690065084293802910257083657332163436926675152166641732605325691260928427199570282641978792141401089012990308548930725835924852537935876699746638596763509180793019316381930915312556001513147275349051485135489747004871683604637193369482657107403328871141315099441810036306692446509011503503389332725646299234405092148024576515085329626948763067205870045981371505050166287027051282539834645704555477802210567402160176865292751435045963020404705981580477220915106433555348159062471893916803707518516371105791972433482197236024012043467086370075018675871208992524363336247843934231561893108135899631364008538254252607135817976832635558395776371511418595014551411240116291769946306872829693006388560263106897450783790355647408718478142866481145860709178166084363323467629547347623772315292514652522438461285737643556560225051780724558292475216022659797278778284819830053619928944544653402026152348726224842823900835090244066424584321289615664845941626886667937666158939256287932419635396855773031596202262381040905768937554563255864784831335110857489877413609522452271509315900310828437708131234583841785571243240877366546670839805143307271406755594844550690653568713731374693152353525186136628103407637358591654954074558075988166210345608742417916013316052087992514342730541608293174580885522967000552470219959661554560209877664338748332137076754908555569691002490395056013916211656840532068196735870600273909148623785726468271843602203799475777719164744356390234653973264349888309813919665740821203436465938301267125460005349340389347822728070467115841954064866420449824463299769639305463054721466868536234469455969723868504727724995500837772432619704065797741178895644112818885021248550161010791808549028613027312886684712635708936031159731720964941448752217289117303361568299298389448506965548775330957910688012783383440526577608685361808089904018040441754681726206059647987745074486961108122601115789391547010096614077107128134294983949194138265673199001994645285446246311738042469491199549250032705805900337679532307513597909418841350415962677367727655134657051463437097668385830445723071727248821096811824417679378851287269948960497876677172458960952928465118290239749635372997237432892552996095741884109582062598346032796516833816367445155105975715293076115948760479689833675544148476771942432087844946992453602202421333698003797575819745313807100867557096760277605926417532083550481908113188861771051156690010667828264889535950378461892855304953686352977832831740709995824316512501070919147987486210306144853618777264829315401713125139178446115751108374716259780580)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [26611551472501989533895802172478464,26611551472501989515868194491077633,16414290452791072162805967550126167650863584259,35374939035030261663501614721930245,30506011845625926320801142173078537,285803330275256584802972368094839116811,29856974740727514964384231824331791,2204199261735438742481336073441957535893672991351666636695516902643978360306238570117699769363,18056800352136714126522297369226496335549297864234763142868848739153722975558133604320953326408725,9927211731229301422550642634638370337204965775404005460033800553963333160538118274663042228251334550288634904,265862395022569459069324686621476656154,265862395022569459364706811967606887451,1481023850745307100354381416260042961982492,2308629782568823610469485178274284269999134,305740289611161948329642283204863235104,29856974740725743986936147869996066,265863855375867962913309200399693517859,305740289611161949215212099532488086565,38944762012251852933385782236812331,353584951541336113086410922290035364912,38944762012252443301271329315492913,38944762012252295673273344550507570,40242836246231324721562065900442677,25962752094399687247816819930993718,2341268975356205881830385713793776831861815,3961659608259324773984574411832,285799435537612702230394078295844394041,25962752094399687139712835882325051,2341280274929994897358997897899396608463932,10544838505996790911257796658915108377841251429427411424318,38944762046106646003185838929744959,10544838505996790878585371873455051089480949450164382471232,2285680700788818179598479178649251325657683960683069779937670852977007720600543691621731701826,40891873368057206742228918752416835,265862475865002155865607695309296112708,32453885830526723783090145503745094,41216391921715633288841700593538120,305742967057593103798700479629672977483,281816538684205374434173162794622653517,37159860451945310204367207345001551,568963797115031078192815407667155015275375737134623824853869558648584653880294325963770286748727264449617,2253088125167466402218184047634701275080860466384414799927492605787337619804330304322797343827,2249014053214797454472970569731030379536202583708563653610562405118248999139691180345384539221,2308629786381926529147720057935600102413398,41964343434077515671583358318487119015909215471751606002810431728223851607,32453905642403350847595833979311192,372203474559489802933572223882201470042,265862476172013705378482625205320029275,285800814810803691075644055784470811740,29856974723799896564089489206973534,40891873368057206490011954241606753,269408099156990343750078204944663368059641247310124130,2308634438760962176933665933857890873119843,4575714142308980684023291909221,353595011675925481313622101479824364646,265862395022569459364706778965074809960,41216391921713714629284258033079403,41216391921714895220887385137386605,212690516020836418285482280756957942894,34401432955729326045929113350575218,38182514112874553384027644815468784670641076261192730835439119761316742586750221509046036716227692000366922863732,337644682622688423272516633379289797749,4912455596463820727671933408377,3248480403915305045320213468283,40242836246230734317731287641003133,348928272010818129802198241841128772735,40891873363220765053538114991789185,40242836246231324307301269463536770,3049094187148236516265884678856758157972611,253903155380974455616898176337311634564,40242836260739172444787531461334151,185633188486149531933242856498124092229424424326282,11330096293040006539402480719477573655202960523,38944762012252443247225932884710540,3248480404358008888690196354190,88431287059663199562113333663126607758584455468175,156864157617870762744337563727712851088,5358087406120805716087221326994,397739251164516792961963157,19148842992262549350840910433326230,99062617239,446096283949101959950210202,311059148814575586827084950650304992412,26611551472501694385977413647635614,8438462950027488275032746026439840,4575694797429831498292830639266,2204272368433508889510187799013754236908977275400789407142877394916521117125371071051382690980,138253991962742876746046859520825103526,568963797315279862810765022778570645741986886297894916875682262151224965205523974853523571090037259670695,19148843016445345784024781799429290,2814898825899734948486219871193763530478763,26449272401930184010181749831210156,236968727547448260767086522290024252662352056466834517009813836977,37484250253796350409202511431046322,289791500574969112473386972039515608245,446104400660633770826765494,343615741612568149783125404800753407160,289791500535351403996074101564446774458,2232717765404121563067399881089391900534925163456494378224851190724043735847265084822422066368,29856974740725743914823576639247554,180791640716103037802978328794078909636,337644682622696886934710375181049500870,362234832558000212017263669949102101704,3836087548218650282393803440915119821295817930,25962128096455789640779783964759244,285803329829580036330057194135986017486,40891873363220765341772897511544015,2236791837356790513528036482127426852565863798957107800357378915260327563652031954627758691536,29856945013239396436858044321010897,29856905399158139304706844298581203,25962752096817538851017280993006805,212686865177196978851373818865549481174,29856964834787577434037588602557655,3644650234838908665820970751193,22124680549787531966599505094049096421189522652,25962752096817538850997489246409950,22717804196362452921568692107744480,30506011845625926572996116450415842,35374384433056663080426609337603301,10794834846150292915268020629002363708123714790,30506011845625926320801133582128360,904032306555553959085484315401121974477038676600952042,22717804237470210811408947867817195,354244615769565360657607717522465985773,1041742300027648121659454734575142978405582151581570288,3723877189608053087101741962482,372203474579310141894088338353777874164,539746387497260025930386816404320520631783422925687570998591853816,29856974738307892383735682780534010,29856964829951874786206165037913341,1287202962679106736687261877917840783126101621098419454,186104252313358385261837534523937789183,305742967166545125882749791263095395585,244591987919657472651088141645614847234,16415090826825700055800632573809323406120719619,1377018814961397298710094143134070100016189727008232709,3723878398533908730527935534344,3644650234838872628229469377802,353584951580955029456525739244800513292,252563705030939839788697532302248219918,25962752089563983933305310782461199,186104251956814728986137381747525162256,22717804197571231167230731606037778,305741506674584039602324779197553579284,32453885800303577860326058170488088,1898643865285391834857851284582281761830494340298133148901988453218830635653278033747999757593,289786957275600183955413381805773591835,29856974740725743986867969826723100,350936555684355638941192705867319153950,116932263533857540553524040141639520911905914098978,25962742176372263093350481607529763,27098557110553226165562959485932836,41216391921714895004714603023602981,354245183993957794326849152608494523687,180789044280397931634582743388680099113,24502874167286566609022247913329963,372202663164052316589805480618274985261,289791906767859638938543304787067802927,25962742176372263093370273354126640,212690516010915964745421141548668556594,25962752079892577412450068075025715,37321971167507476194809173950993717,2341309521597240974910751986740209737209143,3723877190198438993646545802552,11280538133259982205459231384879482356524236259778277807417,212690516010925636152086164764332397882,3307908780684068547398826661180,244588337076025294150126596262206149951,353583896776796470836774495817057768769,212690515951494842859830994535776785730,4660955911744665424254986754827204898518098585384515636218665976870007432775450912639707326789247157316392259,281816538684202956582497904731738084676,305742966938749651101484358611524523335,134472424053356799471116684176497905487113634747722,265862476172014913714006429475520648524,34401432877147376757435356195067214,354245183993957793293813470082250151248,455767690506018993347859796,2703702151933648721566110946645,170161630516349590461506159492251129177,4912455596463262281318677255514,2693930422095688636439908980061,26531454602746153179584706511273462101085011484892909366161256273161696498746330486112,3194238792169656857762122485787646950618856727655021361001750333314803998110029156,626776343575517036551323143773286458142089622235154818032658171791218144783606600835197401576475712091724292085814632,281816538674303064078745417750848738666,211377797268779048356135492114489802960410712107731686461487945901989651256061470396159340,162184233775764140360870569237741704558,25962752021862366931282220647486832,337644682622688420911333418336500749681,2285680700788818205832955815109664558499126406352853810806323581321347402358348575926964229490,204715715834672573900997489475398571380,29857420400348812579478538015905141,29858074087093430806254038289913206,2430960849251397400700777891566217050720953345262161787882689596080808205312169343,40242836246231324739686423089124737,22068687851210498055109441380160898,1481023850745009971775362352316112852751747,30506011845625926320768148233295236,40891804034951787901631408023180677,2880233039618418098300670509685155801666952,35537218121318102842192608975623561,154206999769849879935613096073354286474,2901971893276794588750624522022908462208395,26286993318060046896767398479762828,4660951425145815148687171869684874650073348359612510535130831105121752979174407466183965701171473291345171854,180786690877146625427060645504041391503,204715715923878001794837172006498735504,30506011848043778176238367545791890,2901971893439053865579837921443282954589587,13732644744760477662857886165045544297675492750495447061909,40891873363218994328232227413595548,2308639755673024554432259088073268546246045,904040344814216246511890287541567807235314452946589086,2308629781919647840565619933301245562066335,34887487749443295939750941810955680,29856974723800044570442618959861153,4912455596463658604682418623906,3169272790188170816862733473188,212690516020814649356425727430185981349,285803329681024812730722144474942051750,10544838505994917615988695301111162089145938901406823224743,1287211729547928504647561370817046115738516938911126953,957909102869360940312429130533429382574964507863979436,40242836246231324739686416377222573,40242836246231324739686415571916206,3644646608061341673967591003567,281815889647099267244372945263656179120,10544527195184234755099489966588053337700559050511625917876,2384862342142168785574967162769452853564853,1676348235444394245954088388606550823215453091420083639,30506011840787713996911622384948664,30830530399281401352353118770599354,30994037522090575153807239197201852,30830500677841897302371705392895422,34888101777375073651259213396514239,29856964820279139541230102888584640,1355839821426647866195393432170630372398532,265862475835275876673440246468148991430,29856905399157844589160423312856519,289791500574967903547567403593855800777,3169280052597579674625787073999,4912451970867007552095396337105,212690516010925636151978058582066206162,3723874771756197643273661879765,212690516010915964745421159140854601174,34400779250852148744550652301317591,10750069988975951311920653253402907493377283548,47811409450916735582918719639035091776987817269447303168529900,1329276535265311704436321988651789194000192688179837423149325531614212544830007413695982473378052457194030299759215776518744197872926669878892031]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 45652377393693620594027257323001880519601038372853094880799468932203530690718181329199856919103109396389423409387958456487834786058286009500588093293070550444039467286944079667506336607917485377706000892634058314523332447003376424045519323647099981024800230147782438566067938062674700820851022837375199285746341782420270569713913051958520510962934894041159867247701175743390622782299200253286924839562087019735145508540614909947971133126444588764541725515919944964506984244938234806824439606267609849342146208613249553179601262293513512805090001591083860146557420897828164533735851217252451795967815638965773178113281708641300475838980559279507013688578600108918797813087100292702822943761209227014204701887349749606838898325237900713427120595327123130220938972546403812289272507575887329831868317563894156076207313760353649175205785199249446997019293311081943098531234030715610983607906962667486314403131550305622035722348584588614715676118728426877970571816459247912384913709351521915639857984534526292809835098132473320262550831593148288245093423756173715540081899277761023685107948202588760787872160836777932924101154103561817372817857364764214670501568989684759320210949470289392730390617958021089560574326816620309853318493061670846003455845362929117320416781901274407234915503690250446733910575744762308084172594951893295798406084392326325930758334044127322439007283675182821216664907626320155109932069706118424528103155903723023687993130285707245277158688026800533644638140716584636578614456518880615723232130872532719546463918918730661343731626696706559039083791810995638560155818966442961544043675405245179149238145933496883753267285828430066402140386393984441812829435020407020614720627027014706882571743153763625748528224791079241275463832531568505427169040340837268769261625093754978020837507136687578728508054548091729692648584634084517823588587559421124144013874655596239291777693369769169263722226216915223670396284629149239620876860191533655120500714821047852739345925776436828405941069174484515463928700792798394440523726173100303232407479477564681214895224213329759656313746456124409207526810295101517162880253543231791789740383940044040485385449882549223478926470893924722872356257134596315440253924485946100569631050199018976324462273243483920341733640701877549978953839649798906149617180249203825335203715335671438949721801013393912829291103480716273652646643861229892318197904495998782044963643435189404989880840433055530879137469841198585378582704364338241362611138230099446571374279042903410670365919219606403474463416720359294689735558578033759903546999519595178818860759772395844999055854729364822040131326311809135585969295221729907627173767901378127352781931926144950521182016157587873801044702004088042261985677030494247939415874693676700180913275677450485321985417229727681238961338823911595551907330966276197359310145710479413607672720027221946817373216308675592679957495789887830407392109218998592139924453442278064387772024664244019075400801922188505016542353554474421981837684494712123633559627431933669243153487861705941612677169438177311039388187764360312040618298336138104200749041021728948117346774093572206310636131327387460896937134822783502922329285620080128381890998539128750577198050698718493030608104977165602971951048131020328881329797373741312501881081272465418588687916570916492850843940537115209489066253480299298693135826079893612334547155425708147017508819882767185966212026464579009409896869128100670299194469197414824121397862205090730810053138918142564327777000781966390192419319652678551942177586717592831427999783957698821898752868429314041005789760708040982201720207488129894537651191913213378338355399814132027653157398865129621228204984750709162062197075584729829114251275205467090872967727650940078167286592528590042890553214384197211064489333558547763451050361645307241128682641673967287490652242023960015257996186458040556089159709216556959687672090378)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [84329412656446673457810329072130302716696410741731962567195034604969350204403219670291116504745750596898339165813,10544838510016188251533900306310942291436749129148376815304,4753995645838190659735691204350,35374939035030261663501588951111483,16415090826825700055800632573953440793757128510,2003795266946496588838275863450103894021956,186104251956814730314357044429629986630,25962762000337853134059480454010700,35537218121317955232211248051066853,4753999269073820598275452966887,351586728002387962581041538487933835241,212690516010925636151978054180261369835,229802647553952262426221692835887872144783264706851297312449186874469793961965,30506011848043777960030401059362798,3248491284690277327364642052080,38944762046103104066176495039059954,29856974723800339772459163562973171,343615741572949244039632369337932781557,136649414646,44542588175880816695125772303210487,2989201167175623515244817310355978806433784,1862167348761093205970323260641212109592569,36672854822355668758200520307480570,15353441759799980340513691009729619380669557670331469743092326395689487474051984555852528752564219,15353441760795537439376495656749484984645002469287007192799635383097487926669714474060523831597052,133426354173,4536115777825355249546074101758,54455112777958980425727]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 911661759250256467015032595832732628627103948536811498541187533530150696823200686314782403686789204814070136042426339276810779677846932895251615266085178983009118090987640478562140154037403244100780897113680661157873536704993474256729478986661844185624760670873237346715095625784532961951607074030634418138236341564222916493863784855902087207653183974066803407632944645922561990214030416953154198216464684118258327270664774574203527825255968733489422260331004131098377551361006743321085996727010467470332872107593204135000713201058627548979841186324741266883060327064377765478648998898649932985735897613294890554927927614189957375633463339952395527089461987826169579632587482587139801153820420688555883345388952316299592393605422575475112885504160693927104292104829054482976672341622639070060929974557839161936262295769981234363743128392212749709105235231989573938928555104366857161211378956447347875209251616837520633235558556671563319798271900059102552960390069820301094489270996526335326141350877193318058393444276012603619225486901719438293896059337264813884948649350989111756826398600349403079307010029781772889502656751908535502160338911999028523296027383037031740477002117052284951226942516846413546739724907923432842264624616393899972332498957541078837166473267321100391526541260349771224597568945577171836622556721627484278829497919345756176663454672567535269444947775117896274132155226072343656637665186586868147824524622243651457160173847710510810359689636333584031644067817480115933661116882248838877119577136239342743883597488011395971656059287822970420862330018932385302232677060577865443540773384742006443944211724513012780541098650200044962300901245607839625522457924654546282047293160640598632015045006371266559571068522491315715233964659987547547008169033212134860888185396324713914747967672605482729198080671545750149726200473805546498650101688948939007158464833235429231553332649263614053366606258375032740114823471816837512855380142956612159174807592506775965784926577902940606679088816380558425150281191399004538919138724494321351626619159357012899775255385225455600328333333649351017949608694328087068647711302390139225452731214525390902378878515465221517204470516862139804811662879532703444565519385668636010972889621424573979535982308779382311200400934804575520319645383649357365977776444661895092011948692907068649998422791785501786689748038052244984193759192477981971233174250645277566840493518713543521483214978491683014575288803346391542183240543298001505924955843192341690585044791688382712058531158235044299720325292791838192740395286276436648510401393255556361858257139853706742777554232087793543228541523635738904135994671905287043269021911824672069310093450162713760651003519090928532164224254660739159033562006072560609251325847468452876465038028961694568337834554383765881760375314277829103643903162456287359140755237527617552)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [27422946905149826026989546490664961,37159692092101738334143883918809090,19148456740462739592814643741038595,21905774902143333542426947486849028,21905774902143333542429148926023685,21905774902142890622410794853308422,21905774882800077508576728058009607,203386325559850936588295129537867520008,36672854840491326993900825301063689,3169277632975053047279622985739,3644649027684030461684249827340,3644650234838854561045811730446,25963197755239945819331059543709711,3644646608061449760358647896080,3644649027684030448490648082450,3644646608061449813135206029331,25963197755239945819309065552828436,36672854840491326993900826643240981,3723874771756197649870732564503,3723877189607836879129082042392,32453915507237153225034192329906201,5199488416333533050810229987354,5308427139790646515001352919067,5199432795414176724581936764956,5467009204911340248280034842654,5516497788721093635854842370080,5506661972385518376906142914593,5120233650661538181613068163106,5358043881839388128300522248228,5437269626206829298261298419749,5397684562711358952885683886118,5159816296010221388152397010983,4991680133381109799695511459882,69453588539462873878267214694649737029051133581286000594997640540218028749159804185744379347389421612,29856905399158139304706844298483757,29856974740725743986867969558222897,34401432943640363051731204000978994,29856905399157844589160423312758835,281816538684205374286563181407927277620,265862475855098636879760462186579236917,265863855375866753692341680591165986870,19473292221276414624823875779172407,69453588515018442162208909353321291213011213033690031694418424386862198306753199215778581309737965624,35374988619123491063346348387080249,2003795266946496588842850655980383863052346,265862476172011286936547585587996530747,204715715923878000761675388690687989820,204621648525601571337586618223614160771671452457024,1211817838284826833807451493486129191539857283609041115365358135944404750822905886251977337911734000457793,1287211731689061386545984753071077159515751818330380354,32886730854124797821054468377034102546341315057731,1287211731688832716795413882423629771671471279035390020,10293790752360455773372462319095173779650481433694675407833577502047723352720084603261850635420925124028143685,904032306555553959089378686600246694100966922827077703,1676260544721728074391595157167801099542558120644515912,48552154674371923908682,3238702954436786276804773744030983107234512401766627337592902045573842639891765323,3149774629902527438719471227544310794003201053543415384410598621055765356328294476,55635704398676391729229,330041766593454182076880974,27422946905149825990960749471701071,41945072953197184699051416328706128,43893452080509369971880380652951633,44217970584600067152969677655873618,42269532085732840175766247762401363,42269294315407874408901713030387796,3169280052007283877461758482517,10794834846150292915268020629002363706244438103,9339695328109220214949889163551980516813273419558292078008509086701557538111541776137856250135578197418088537,4753999269073820613670762747995,15353441759799980340513692334945776410891240924566423328788397134192022274281816199107113185482844,186104251976636276724538826298281400415,37159692092102476203906832300873824,37159741609704047619117828265842785,22717804193947110634070183063885922,2373971973440353332822661843203198518171748,29856964820279139541230102888487013,1287211731688800049023575474438675809482392146913007718,244588337076039802588686061849445570663,388070205934956382462777450,30506011840789337598651277476894829,5279133646005376947520297605237,15421809464636775289148496988713690097102124380224065525505073535315287438278798383224,186104252313359593744520944820638881914,364893450808846872976452720832508139644,1547629763457461005898489811712678171299861849355524229,20562681030476284770780272601142349350667851920,1379938530125022184627135854180399204695026246110943386,20562681030476284770780270091826706773351635116,40242836246231324613532849448196273,244591987919674398055284646012853328120,30506011840787713942842038577436924,1882543290307995109984180044337206307769950996889630050451329788077495489470961917,41948588736767976602444545603508479,194765655120271648196706815903128388923806323939588,99063208197,186104252313341461628114156462893439249,30506011848043777960028198278011168,15386816557235698170065789170506994348320332700525070044040881877435646449899977977186204363364702,3723878398533908756912188168544,30506011845625926572969730588186978,20563034847697860612042382828275382584591685991,1595404420911676969007388216165292910117578776242133352,2703749302401941072917420939629,16955440186377570170211019391865239555545325002960125367906935003959688776236839680090532349778294,20562811661017478348625540043866176168556403067,25962682755250377395092883033856380,15421794621538115109092982404396358906318175221957715246164435016387717798478828312957,23773421985572761190621173329161529265876048255,289786876145961771415217476801295686017,15386816557235576627278232193149867291413613619525964291692501751513062977629926440148017441413521,1882543288761976899238003633289322938710461651634663929551151237645363705899948435,109371014460404373486023891792831350626965069053690723402036890191444953716377280509839991454539717012,229281433779537703276889103215117707391713539665203429562608343060407521227491040207608214,229281433779531366369449842498602459839714394645008191778766674859503335960655594888403361,5556073181990670771098224859554,291121134763639718960558638954847082916,15421794621538115162996420693124426435230655638837188639568711517844602335153066121637,15386816557235698170065789170506994348320161061024493064488745742568605615271412678404519799921066,16020945858162050577516143878617340297903639828702286476884164796043040232739248861497286743333291,16020945858162172009143295409182078707349598172509761800717187238838893977375176054255418820303276,1882543288761976942027951953661664905556417864469214633166336258262885447943100845,1882543288761976961776417048582525896829360998295932436862949950356517997379361198,15421794621538115270872414488250929382315003461959051714933906958164060101205413370287,1882543288761976961769185582172096896129278082130193663898020718540155513054468528,1882545100663668858538634150689796491896148219763829630536188057918923678174452145,1882543288761976961775211845049331654122704526726676564911058298111180902752885170,1882543288761976961774408376027202158984933545680505983609797196614289506335234483,1882543288761976942023130894317623659384986643174249618305651765203764797829323188,1882543290308129913011738788267109707706408384342381571343958628194626319890028981,1882545100663803661563782487553311406419292664078069407525033593545380319340566966,15421794634203095940990402923210394073251438642745758344563102012629003258675067656631,15421794634203095940990406539066204920254903417495484053706010805469817042230554958264,1874199433569266839607158443916762402820732938589480284362886140851263536244721097719694531001,15353441759799980340513692334945797804459256777188596345542272158323321564033824864500490552777146,15421794621538115243892719757739879791404284317296117408783716552482142433250575686075,15421794621538115028196687357371227461895580247295178237263112728453689680901345941948,15421794628775341757987919271206183650635916683998861906784794524939724077831138613693,1882543288761976899238003633289322938532012133903453064295542179514425547521038782,1882543288761976899238003633295310345855407460944243599371081725923216208629111231,15353441759799980340513692334945807677486600704424849275357367502426351460449018665979670644431296,1882543289866310307030474103312106664460330676862816048547363726374300355125877185,1882543289866391186870475555231490665505591735754836959980631348091743665956624834,15421794623347587574972263547562759756181087585976794627279321318574327172673531845059,15421794623347587574998594432866687770363894162000606222740837609131705969545675839940,2020866023865453599291902623414184367202554688540952111411444562928127565880022749215053355461,2069754887418972188015773073363992234716473345369052390746242238631678626157215629239883962822,13350953913624430680282765669273493063009828145115453942342440961984196700989094231113801568623047,228784110543123393506719726864483184748548000668898812478425178532991995529078715859114440,16554934467505795885399266291009037830241547966179814426576827004954711773934303617134965144984009,1874199433569370591128918680668534777376658445717642693038344842091629174168418473394458892746,15353441759799980340513691561950216836943456511732192700330516827902146577365724487776957578910155,8440970874193922852399389418879531614864425592038520318904084083171128150759378322980787786478653616352139724,13350953913623580747804746227906461724720374937750392002214092835105851437588382451120713455409613,1874199433569266839607158443906887969406016975720059370050711239304089914123300058595871988174,1874199433690861503830138562556332536763007214723351653402279431333018154015663779142179789263,2069755882126168233667785188400801483525766264926882977927437191991582413967828176223534356944,1629755116409128509252846493371154296577952540868239316208505465400215265830012803539892967889,13350953913623580747804746227906461724720252329125098419009156017454908274630630319334725002238418,2249014053214812279480662581934954087938460274783008911099114111808589294901615299674556373459,13350953913623580747804746227906461724720374937750392002186867586971200767938410234381959078353364,2020867018694125737163000576091341524402884044915906874812654105996703095249886842933710985685,2020867018694125737162338008442049630352862072051493533568101874021593227459370231195270683094,126335341606338293392638737986126716256814451845767008435132402288467478431315160325724631,1048269992927792574134287951662193234511343405923348479545118135951465740169019210562218055506730056194520,74375002863876182695878579769139492944970935076082632867577177080312753928811255389667200829843839449,15353441760795537439376496319330632350422831916187367183571374175242647560255546056687356499237338,1030407809984005022542816817749620393737620157963805810802438623804726375241336201726637406736587539913179,2281606628836201113948679536215789837464625114597679429669693202921281825812669593047498791388,13350953913623580747783034438151907566037593493929906829972613731541916888475020792150542013405661,15353441759799919632110810280912349671824799075489227474989559909818837254990542493120074724710878,15353441759799980340513692334932317831125681457291262837998762342986502991822554578259938747652575,15420191354672630197394301092172935189383348283870845290301116780828992702283737296764300079962592,2020867018694125737161785841744740636042925859502852617492509250142580981475080484658543892961,1030407809984005024034907943784744428270699368773444801035472226624210286282806370681724579292012992043490,16020945858162172009143295409101144558867924647308372029444292521319793543572461409725507944880611,109371014460404373486016481099120162390457960510650167376201917080056854848646833815952004106691582436,126048867998704859778620934724154416657477697088919988540563233742900850653748065016184432131163593189,1955680872622809332794326792089303497691688063478739875934182100342378565495752407020318005734,16020945858162172009155960389838733178701759062559855995592007717819264942631782238005161773275623,567690469302668881164939505722084818916271739837061363599281951500135385460062041699191359487043002232835071187393000,15386816557235698170065789170506994348320161061024493064488745742568605615271412678404519799921133,15386816557235698170089310542966682618006853248916174126492350452550045499400870961298168441051630,92604047131251724699296833182813537206488406687225359077513719,1878273505521920975009549828265364659351180112727159278577978082206669517134974910644741773821,1125544800165660560107372544263387391787278206861679103]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6490341057859006704707109899419840404133834139840660515905463133430184460277135037778058763069880687542676455374090334121257977338011480428772121287277040788321751882927543377062186963214012940928958483845429306271473015551017401763607733294719890738465395564805119512081663450456479476057661342696049163502645829763672065461324620061770116804467317506153858506666456526685148924048843878986451257759950867773262812679770201838156905615526968548370478984394988702061669026350129008790765243129310806280616049556301757548088410132340100222958918071911574626957298149505109584087693712935707667208604291187927288604285225745716087101162786954389378933117734634165820367141897087440215350715274198373081689565447164159631276724170071071113326270119514806479653571108343335482887228374720503211294734358253853626789088494828672700683271880371487609549596713858761291687112275960747873249006643117969213567538210534172282713422748897214360162611402662889975799047961453815730160592860008179379002046481809893167583647342566371848297335600405278326303349481300043281943251008519848180997137370402002042742833144829230039185023287876337040995179347386179055700433484158286788498286941986226663358484031883491458676358812866713567837391929837862621365613641685247060822883453107448208542664691543431272769795565598028516983855648487064986257159648168879591204193798572499975583343294016864081771887124115507460866004608816052407760797614601380579054965921496412418433223426542772715468707556078634877837998072100462888550561118014516205152009750547249472091215162244325555305134057093085100768834618545516815107610639042409073518491503532727196089744171091087023408135803374497137188667975457993804692229057283625894649515883358448092269775321375031202704425524709020134618384672429466063467071548224527694824214124227533994985908305809134139312854435004683346080138515995904626808084545730850518912035558479809504225485244475763420879354488808470113379061310862680455880173682665784059636465877916661369805046994628265183467183580875350812635416855182155726885671682274025238330067072057885454054004969187585712706803021984199111251219611809160472396503937186450557890435746905561330922788700917427459496138493361223861918830863836792966343285426300894517409592129690583639680382155946740924779265227629419529991744581241875569121462605253432487377290567568904982108870058223414692683806523275059331483968533009196601685208654760248564084963701030925694274611460296165377767778467708839976933039665538497789095344873160597686009139075384882083967504515272775280645898493201289259770063439894227512008664632079359306392947979926361066623040379654950702657206174209987607331579864448094625861455184569910037138681175243656862949035379727633264269440036069569855708069320671603401257329917379904715077588648822748746125956030681698890629644663081024881534078604567103095179351509652826485663829686495307819595634444752120927283094312414543863824294055499577927954673606596585116881727944077767157894231257829712175361223458489784686667957564680232888804472967711757713594610714945453955581577231304865197281670971117739224106132526863899110178199006479794636024273818344922720949110745827175644234960626451575709429063316694223615404285048901897935826847332732745254551324250304057839586736722157076545483803493668457740611506016566632144163149660378101001027087078625290637997047357025829992304374954550876736989467171453397738261217729708402828505425196997655819088106202911262775674004514002099950903229314631594916550102223710893773774448784126767511521608817646708137966032777312189333034495383477403306230985386764013192061124355708338)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1032591779732478684441511700680644899604351688242401379418005165327004696233228045503562498629263761906231,40242766921589124758391021220960890,26286993318060046896767403043167110,30506011840787713942824443169250183,15386816557235698170065789170506994348320013932473103879397275811810559573380942406682740630068214,2177945402042579981707936028535229224819704,337644682622688423272246417401647569913,126048801236885781492040523869160020485824393845785534044308206184970393753293277333584857819556977662,18724296300861998705130105481437189528284779124516877279099258000217146895313722595035578670816255]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1474839717281969720383109250666390762177608544254043384335764382391613165532473827451945630221414232055676897722220894740317851697209707740140736521140244535704171394370033298502977052801979717314612709140234191611378849009649344808855419461511424986462441478981207987524368601968673024160441564125262269025452322629041807289253352815824274948925210110417194464606697722489466687810811561055516688123360444641973690143418508246084947989961226433241720311220544590614733769795344512802827888676087540791294444604312375501369084803077450436933152083746405815658668483651654335574121062615411683295185614429442205908995084152706130637866610525522967133974485860099596712307963315030774843988905098352951752648343131080362995661587622809710307760177226707097426683858006023480050951933403604853385044294279094438428209840875962885471741174214800857547056723271034635294981054667563545299600643465756659152194040035616264878795744504002057749449143714281327931181815341888835850296937273810850771355570766577858655601233660086048392081920615078081337992855897826602088087784844683038570445326290383860902723081321905545685699272752670260721668923672116314774163663116159882572068161848522834116512794528398028134511340683338442712469940701242587125329410160684494209758835834419766298050313412865450398832297203110166825750986593097530731052921648382167161365168596069687257323808923782485868052438855544289539269835228339834319816314711776441353187473560936166410834764942773089988657181042649214155317832784463286769819409025946011640888236659078123295703941051188071686434035387596780714986048321940080530688187926613248560229974180905669569110989589795269841756525829933427746917572852857569583722123134759813614201393397562565656372918114332465482604941348248218645438075096983365533144768311252834706776765329638299423546120806655786007747608029670634126548569590288174037011240338121377617818019655968045239416465125037149233469699600886901744093220710343011918466952968672050396236021893153590978033805711968549819347555430094379996764985415850720108140969177225463666658507524824223692217192657661089686746011469404773264046228260718939288437856360142075964386005729837032251073781781058830479166778188426368736600812276112067773218643594205081601774602447409012960984064797394697354118593176328143279291546861616109185530701903218794267849745108352097939257972554226612586252681604627128435676094073269433103349562855605244079833926183480047087163310659384856018539755824675840288830330902713224731716305302701553893734625068159062784491710378110332917359494045875069797691062503782636319122847533870912637060169740551401163309380075067298804273536061317794146880806189818300567521800932121825908253163208013789934857554271579432110216915825357072297637049478428009741962863080)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2285680700788818201309827329277000674839441596160753383369032364099695182840082581329789361152,1878273505521935811775609029602904583535157950375791796878775599179808537582141075753353190408,354251593780151451666852537946102471690,2052702877929124645903210152585007542148111,281815159004974887521045105129060310033,2902234423838251931440130062349815307672597,150108559209487970577498799241121651986435583859747675056010667501009159852117914396613987841233165344,21905774922697433659117078279461921,16554934467505795840930580674295224012888688507577283146291311439311440921179924403387687567662114,107069799875594255117247568271252386866079163740561418129349706,126048801236877326025360993818004142017485688416815182341759677799531221851780128047288418605252222043,1878273505521920975009660364046699977096946872782376207542590858183434977196922286173837597820,212690516010925636151815924593944468614,1595471651057511637145781069908116348316134054427729031,153395109024460804997003862575598428145088028808075243757949659971502928339523948219077910856033148040,15387285077003681827623542942275490654499507700366205743116880021549745249627070073632863887138030,109371014460404373486023913504621105181122747302667515387289587987455562193869324683790001850261445871,23772953751053621851310127175548314424260533533,99752125782009489842670684273282452564096319593762,1032591779732478684439993916496227357378300212570032146607136082535417555406193087175391305244138144898417,348271771580987055188166378730661354866,329668097554835392978500526735466339699,2341268975356205881830385299460412090522996,42597625844085420423870014295219584,1379908198880856909654905493161319053079087919266897299,126048801236880309964779455252396908722555796760483072824599661483870540413830637273346395180209315227,92607676371037699042628869276043609998903243850706228126784951,38095912586684704168576222567215185742734542245312244258836640885832817309868666883464410528504279906111344874814340740521457,50910530097780901010788200485915511481669654587142427938398325697372659199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 943719968858031683290588232010219129818697044645586565196712215127001229418573637082873317956264187240804148155528477247356878874238498246229870371505361805336217879486454224671544855394390187975915926777242494480790418039899336910721246685465611878284338427973862984197632119301024903808293623227206170815245169001879028700522175710714495989482234576376042401049892202093727539934257287012097156852253074670443422048278553698369522962922559166804801814901899847058967470970305136533247087005043040469373594622389980425151423352238793064003547909616076179182654881014989830167195804697699630260221771266490318168826305583285509331182359154006282332034643088030534917647837572585891558846896916271688375787596010390584286629406655515811668830893778496712583617386350681642505859552494244685330867095260213147252066782730077981559335656779360521497988410088655874123721264738676446440706313292798887152952054492300638448385571380192767967039767080640278868620525699217565183721741009819680503395382028756275338670182096434145692637438720564284825145684413914808088145361942363684151987536329066140899467558402055044782211795279787061795254890459521245654871775972399194936089492670735409235381387193729682970561611746435310891051278466130573770294266009049126752215994028452114826511265412595475132311128496317372966154839809767950920385150567547827092537625269579325352058171392511965666636551533045721521452777608927924834656184382241363994391459704642298776180111443185327047565990641874581012648168748825534177312905717133101237292587938973384321132138987790909348411157617601077885689653074396002404595104909937910501781772079899656526474630032304496091803822314828350702912684926828867809182415905471989379739656929229872090506025372777960936767105130989193141499270618662118280809474864331894986772278026182734701996742370058914759647772726305138073255357028217832328347884624706501702589484969827960946048811705537165121419783354130868312289225094743911007544495436729445896631505032622579984761360841329802991957866077810770970211440519326977334310380325926162233932395563582387692109552880023709512003236730823345121514750983197018543806199543392898496980595524599064008455809437942274125624533064021971295032849381433985989924542974650229428626875187342065996409796661347064619251328393539838256794994187794271725751886200459540297764110002273567123515617208121586116442078787649514787524981071939050872043692308875952071378417748262179584766408546097447935293088876317860686395641413320118737921535814949525494282291254665941885164269263698192631357472051489634554095574617707083821031534148310338027984954280437885028994174991861858609936466451915886894109912206172671778907544840596844583347045350634484747965307616962508722641160719227422884120747612101771690829678501489886753670334757929695921099202856718432907411923649822328408)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2814859607345034342104000622520375800077852,69297290635568835608196496978221259770957522003874553609969421320254841368781889267618543864395046978915691241000,16554942617142278038833872965157270571850646094245835027066116460956157527735859094160586381762121,4912451969686127687807693790855,117292286481190465186239730601493258999074299944611,1481023845552534834158399017957915971821220,30506011848043777960028193713594051,29856964829951874786137994779205551,126048801236874839409178944884793297701438558544657114811042580262625209510374954624695208222147059646,1764090259550600431028786122832968908119999,40242806535669791468611287131791308,180781498273245108719594865625443508173,1878273505643530491383079408996200856782596846181193685446368607160118072633502302386795618256,69296061313586235515606168153926924068504549644634467943448116888915885492342832083532692293603764679146903543790,12176773166749205293149606638955310836053286895,55792861126569486544065813518935586026170239687724816004189331717559175049349333122185342797757879237416149910754356904179638933149115697536720658647114272659841023]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 180441845269776633922093854987285251401485228504201534113848546342542662091910650444706070463119984955124912134254979311939356784630954287345516614003969124262699050694756360022311793915351400914085013374564873700894987720632077681608946219392037506757281865680652175109848408800621323745011674614694183424453918035927706801024483023751232990731361014542090611918843501525724978753705245243893848058586524607577362979305523829884116550932332929317679641896381365501495555915145106385514214164129436302645175717324410771833704778371525203074054727159198177207838744358539494520369018675718787038112653472501538818498804690747055168843218344293820652750368288048276270038632538037942124662731089341145267912187428802051389001730821088019473550389099121526132005978275628458442287628231495821470315456262803015656233788947889476321905897671257453798357117772950835442308023716633059646971456450981444824168968228994661546596969144652932745863336243094012310109017263124183664261436503490415138591275704709278351776119341476812622441682510415834857977976636610725602643319320576662804124691959432875028247245655828815087365063757251952313899958410277300642007530411228092778315504101109532840811261776499152917900888282372891544465226281635428652156154644361337342130054961558333144930825311666146581522603913622867575054055525986950931620604245787099940986362965056150550235494892016210442499696214740469642349542589933672428240935039447608374132069391598879660682389993092063456114830706898199782443846793202586906900666308785524147151546531981915975939824377233864963604904763895924015737298530552423831915010904900152416190073987094319728588984848136692591843997979606068164130077362453720462137863194444543947347809970886971351621556892923196561593204595717050546348167275897860943368618644267588137269282258421421609526744901144079187316650788575112224276282301001507436550603755429811772531643006537592240190244481935490603015993218337495079805733997265360135742096418011636978461020622670474149397344111497853261639232285386824468623000351628257920035110234918782519103125987017814747442673008000571827504691502709980205942962582719128333773493052024192299780765938588069617423873478919642879698106578243215200423880626835435129374682617367059007078936320142521955861762679534425018949167623668460066454483652917263075706664363249920711312579359391077471486121591013118286044827460826898129490879331965386339796288924036476898109600935672453851754754801948648871835480517152399825110763926884830437850106448623924529514570210653240027136186373800512081440583450894592296585169912484645412648114510625183257377324962639765096388046519689805060673247644415484813251649757799660243354722007529428826673386967443389575102445224792528544861860927956032571647229628768253207725630896638778576150784567872697837054437978656814634725734977729659484516833866437490)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [21905774902142890748511584419684516,32454083870705731396463146419364006,40891873363221060705883835736957095,25962722369331634455210688206872744,16554942617142278038833872965157311710870723484887203757648096108591785591828746332207700872306874,135618089919629541694156734628763021386409741691378165119802019365011402316070098376857873772062744763,212690516010915964745403122748622676181,265863855375867962913309200400767262976,4991683760158784831759117426965,25962742118342052648240021454496069,252655625905636253419665011148511466856953204644183748334762992045250273267476934343565684,3169280052597579674625787306362,22717893406630182542727815610245503,42269215117469833962630544577700224,568964344695344838688612089107159970592083644473990480179868627097566684109212251156891130190307143754160,73348596419527750459825,568963797081648130125786848845409097102253154393050241869115072780829851150692052001036608794917041447346,4660951428153585317336566572445592036081756559407546356868994217931182110895118096490412898411720791965147571,4660951428153585317342534815532926768111821943784415736359994687192032605780563898927957638420424668448137652,4660951428153585317342534815577390930378951362827066994603330843807688279892169875519109350679463310229873077,69453588510943375198779639609614369759497892707696380407927698479417979764155595368473244280637465014,568963797548903444864310991365247411657315380043291837042145797418701122681754989926872297906289460224439,4660951428153585317339053552922522423883863687090039248722627650752106845870086627680857234200375576601141688,4660951428153585317342534815436578703167502713103444221039071189612871312719554276585635529551457039604097465,4035078225666389002887671131834730642056426608574393128952021540484257319804918374146438774376143650358624125347900268986,568963797081648130125786804374914450092668382304565460290295837164430037258313242503416513130842510434747,568964344695332614979630698386453795354899027668000124154893136332633300223882410348654727762691758334396,4660955911744164781918605965461037425026833466442650041189853636446459141870138625855563235864056728471577021,563979396199995419810574585628882651112540181679247457662323252443128927588259824856602297023217074440917408022634942,4660951427880178976744658325067881620545189874693463530944459419767513349183930731111813787159056364586770879,4660951428153585317342534754824523886057788477551231148125028854616818885401203859808819834079665755785372096,563979396200002139591613800237267304532507443791487163937107314115036736662005367834704087305897197879275517099745729,4660955911744164781915621965252658192296797105142390677067812049108867934649287017816023024898781546977272258,4559597732152700545579697946860052671864760792368191242607220409906031687158525945441889261903949943406658078450343059909,152022403593677582041958165382504221919484647775242307610667060531136704970198593479111306044660031943,38944762012252443229207136328720840,1486422505706690099261426303436771876250057,3049090863753708684814371241263970011652554,568963797382029457683414894462472986226501796033184314758093816587902862882288069284975000331046342468044,40080557174451183692190109838811597,269415041646639487052476478322663701749358368716333519,1851276983629368113394409024016956990824912,16458891953818143569227199245614054489710502359,5618723658711784146805758544751913010945304183958302449041670536612156688376370966676704738835256475831540238829790274008,40891873363220765215667701577130457,4660951425692861481995916785674045660911034967838373246380079719766219099421394862574804448960515354939990490,1955681867451422169736214828711228874996024942512224650959605925278916080300334288100062437852,40242836246231324793692236832842205,4620119213670417527534500251584437960248316859358431451607257377649122325821370426791166423265270756804959299475182035423,446097317110909466358948321,568963797081648130125786708021420647257080087583049936902408565466075074895743496524175547756313256763875,16955440186377570170191117405604292869486595624993725372505096895407606397313584040669482696090084,150108559209495430729698160665965414190069241578623571882329014566446259261541262705728897800978866662,5546274849882225553863759471079,2373971310124390039708249346681830655828457,4660951425692861477918860893586614768521211297530735999236540195529562511844471180004682892451766742319997418,37352224621794922869388885580410536809154135013636831048530245644546594048479345748831824041517562858934879874227652261945835,18023425554701117943507465933626576145504702726875530627036880541523836934121174083467014579200493,68845141137694753161213797787904653980141230577909527551338878512500329069555369268667858251146525712343495713262,24989711411647997950219589423768049,38182514099435811491241349172466784327870690477497267643809013309424091148864505038116591626969737383568308543986,2357306247030429951114795393525,2357312293725581489278889861624,184143587934325386236873288622923854923904001940711515711182322403075299677813277874054908371895086317458662862816075123823583737,40288013329350044787194,13069553010992042246355860416995210182237063697913593569790,16020945858162172009143295409101197221843588931919718600486945789467477561371688703232244640948735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4819062711934785548530389198309869574852151640974731398005237172789989736000159238263631142924011455849801156074693769904899782415350096238244684644457968610190353598683322846978504390949598764409921229691079815855534202526613842063082784160229904570260976508877617935925072276602923697654010719596055003319476649414837026235350002773645721751320072059805178767870492998423517623800248574481021793003364407291236315549144749130565362664515318711267604066892498924957264942661964488738025095645935188400497587756078759501887439099486089615805844168309606100539205114621278408305227334479566134513322337860000826946852831104274743608769265628396769900444310669294653984175035205700661741611479104566862676431594150669308375855876865969400510821739713763828014041104061325363849953788238306009606542442329023372775080264007514110593172287721623318554231634992879531803743103229663801778377030046888582969538038442031424039785579175482578223650318380812890949853085977754103914558724010657079371777174458619276816405733891656855043689880560908748445266255833442743866967502356969747661962173253664591337990746971256591433669481741499448150210941094405655138231763318809701341178551939364779458459667694424801552604673864440433354432636161581684241893234537801031654652914072526555763800795446376205622167911619822178571664057009018032495659682187288604886887543351559441485640809960113099539231207104579148237808083686897945978395431834827865587640571035890794739208994534981861973935352239116482018903747356974715546475621929087295103260142104310392185091904615141262989528830982735895542074004906255925389188900413034672718387799728196479731054119076461265616218852163302397921728553981493484047834833544397037235307756474812638194121018860116309995420768816063068893008187153170333768071606489769989709454166414437597141109432168384396596562480729004389628666273447761813918837938246472620748634956717997615584447483787226983155959699276590297465818399234010750514842106160227015354709891500455102713630985009150407488961287311927244410719900671626835834182108064766356837769812838059033262569261764698886475639245143252164673845005333653643737675495312411240541511342855237469943946695016086183713601083929991676429489997042725333255786006932642922353508591149751405660023328170553414570132302144963999607628270862773591723370623502386691900277609275359931391275101531109115227914629318613223095458790003587224396224762458049817234789334640231655032140619493968004974073577761259695349659535199224458719629593787223434725443553955964769813594428034302859003762173350318879222015918110249638103848516836497162638333626234410008488594297048603023285788563468499153910448089209295107379002983531627508781402173031439511848372135769802856380841748851615944625520436090296288079026218336055689309118381773993288044680699882733947325266543590582627656861834340348175229013406136486021869851304459471699108773364979723339382178673677347038541542782673557352457957517883212355841204123152952887396010184051706498773144073191066066160361951141)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [70000501418396166982761320109366707293837525045746943249287378353717806850646222928744816557838606851,22717804237470505995342924239610372,16955440186377570170211019391865251073072840933883243822034019130595128218917646444383420392710665,281815158995071367797147947480680505866,10294171509787712864408373977886704247732389207141240723629534063708041566473004020190641160796164224445096462,16020945858162050414479072318554606227622629853798477244724903067049276321634280539430252165505557,16554942617142278038833872965157300192338822236444908672863818207138250712677686897148657432044054,30506011848044368562052540487344663,1955681867451422169736214842141830242021702640583471013955358844345798089306222538071804256797,37159741618167118958475365855633952,568963797081648126644524097626123118170979481365160994496231070029576675880921548788257763801794837848611,1959755939404091146432101196554170784995997417596784541751113536261142943948554440436662182441,2073829954078822367263134155105095962014879647642076971786737401424988296735301295982932435499,11330145295695090796410666288185233365271650862,8544983082802382994893966830486370494127731746234609314038385956287732403390660570063949202760240,285802113053397515004530094914728829490,18824324433768419273541641257099827,69453588510943374530809336782394095441059946748142252075199947131078045807015322140617950868826858037,2783042760341585984931855704632,281815158925745516080961155106438652473,42269215117471162128203851665416762,446104105512724192085254715,850780496270947030184693009000118460968403774504092543313112048198,4753999269073784573876480516679,38944762041267400769710189517480520,3248480404210434936088977515082,30506001937269170889504483959415371,54457184460176386794060,9024147946090807727622075473611911299459689902508081422925,1101580559825538052688241634953925345907136494561403470,289791500822561956476607513468725764687,22068687843956943137421666868929106,1747791264892740010956296754528368424231513,3179183572912907672899575456353,2040278736770177599026705769059,63216369120715583533289219663243418966488380449382,2562385144524213013863267157474322145356340982611115708484100990542372610385262509046662114300596791115135126423789675113,26043871829302538359198280382489195,47371563053654512607852,2341300877963998888197227455792690379530861,239227898507748814978257141240237782806533859368247364298161247620220394178999374341513840,563979396199975259647104400449994398891593253381330421859297067723748451710358181461654473120689009618877121067852404,13732465152881297704364014811889153839608921599601142276725,591068275460016622355105267477270414535421166351165862723162141898445404569782365103287390389710698978886476791652986,2232717765404136390790515083827546132359271718373090701649500259946797151581154367150402347644,27099309798652244937229145442034301,69453588510943374530898274153627226435233407814272054222128061518462502101773859848063184674601673343,203391599669690787708135267567518458497,2020867018694125737162338008442049630328342143397639311834368321587188280521470405240333050498,9078979841781760582992990694475035759884147348154618269967917124061615469825592698918589165740675,167497332071614554076065851949775331974,348932653486757012514218377358037033608,9024291617547050275415664132361937379975825954274064474764,281815158995067740428888890052562920077,25962722379003040868005932969009808,246687868492935270649699463921148636508702430218887720232337625521187298515921756796789415,164843095365997562055793276340720116403,2308643078743004110782889855404146357969588,33752138297643984286821442514330293,69453588502791748391504318945793126427438170285603485321613255239266153053085178314014865103658984118,47375868976516587856567,1747832476234035840297791082773522449277624,1747832481102477681035248948348208688505530,1747832481102477681035248948348211104424636,37930559327922571190975,16415090826825213277970147000060749493430133442,10348547685045391043256783932232281777516061381,204715715834702798374779566687769109190,343615416985061271416071563395457950407,47375868976515513852617,167497332061711025497335213353482363605,116927892587787329545843521772612853030165166891742,957901795405933698454146741002852098035664963984892639,44541984052677983956524303715148524,6302316158300119956078339666159565601253663825869891216110,20991059122413697081727653020312855615308716670599164861811598182586612990729002556313329331156748099978000969746706546336498,2613518133952963354961952095081645950378739,68845141142178343740678374356377736982953964674212855738491102355618605591369971672901678971764324786093628170996,353584464723875827563219733036420637430,180786690877116401986188172019386983160,186104251986539797038443574929431732987,2069755882126168233665907886414780723951772224982838252600276792558778345643977764015470060286,2902094853357657266989951594485163613299458,44217970634167796698663536673530629,2416733410593332912086616515335,3169277632975053034082530239240,2020867018694125737162338008442049630279290308353128280369218799535374738140591240608226255625,2009142084206316353665429595411869469877002,3644649027684030463883810874123,2020866023865453593863596273717678712486300317408430767912704482333432369864937742894443045644,1959755939404105985007411819240674303058821524757241256972465400369590142750445364379543970573,3723874771756449818464516481807,29856964834787577992552119096746768,1955680872744240959945857235499720597626202725322560429480650073927762099272087677316283278097,29856974723800044570442618154558226,1955680872744240959945857235498075093068881519280405460298092723422779363406454097452934669075,16458891953818143886143477998843836195359793941,34888131550802225155689387042218774,16458891953818143886143477998843851591206937367,14318020414761881342623731065165554527955428120,3723878398533656487157964776217,14317906064598445457302235729657074926240244506,8478229413858387590125288743298846195398968538308496059189125761867161016456368600744311021937435,10794834846150292915297037800674564365531325212,1256566253950250948898005654186422580523740409386557056620309664437728937322945216753767319061955497960222,14318232739661051417947862645639503644707300127,10275850397796698495231207360062300326163789855804297291492218736687020432306340697407668791415064435847111456,124242269616291875014793289422801062073592977826593,287035627364590000918111336155096063342964598587105564835356913419993237984766389349674268312157500583654319064654734547931472674,3564773477729068683117549637815448255749320678585071165928014602140126012957827875,2060145019929749903983484871460,30113250372789992206616953821018881400749414046989680050197162964141416812308488561445,181448059778648693757498328056246412070,139172305585581365450469988041400511255352451002944469689843984327397522382670898116086390955048739623,296748150543383471765231676216579229824335124342558219860532805432042361824040,568963797081648130125726095966603537542860990616760781427740401895245744440342454875870092836022496895786,30506001937269170889530877608207147,1125543340671128423985212530465956086749541596939690797,14901702352332299249825190527684489703169826145819700449492821642956678790401965929462710642133693910275398049458272095797296567087637295,151207858299677793072631360348480806779734859377182031321523889365092975340324572295854397679010095920,980554908393378670689491460920,170161711596484910754253942039917306683,40242806535669791468540917581390652,167497575985475619003102206428257198909,1023782637246374174374468139226923248000974142375568192,249905167909731594173447424219434099521,2249014053214797422808641578925619501341077747736492731076377210198129323957921554321300562754,1377625206665916067359056995667181249962819,2285680700910427691446339945550233922710992805879742147055498141106623496011283953270983009093,14317906073905719052512928335741860477866713926,1747791264973582418266536449509162773226313,107065974425479329696018486509804909754617638751602254421271371,38944762046103104174287089580909388,3049098175319041318000252251892515230262094,5986529308893076864721920726982924237006253714835208698440568451913342787253509860496512961582482464641085552501082424985154339273458890365008747935090104968022,3179240392720226253803887207257,10691527065739337662724047892049519300285565471582461371226,318191527587933819629472958248582372832213009530256197423553550509215014438783373606682935517441110525787654523176148761670624091,23951844287359135757048845456521149511834379102,4660951428153585317339053552878058261616734268047387990479291494136451171758480651089705521941336934819406687,247185070290283686591323013981060731799158396670096860292677158894545219878847343563154272,69453655358316969601916760400855005204354681407265011727173246642102938024810740618190817321753355106,23907090389681141235236121498944936895675704163,25513206811888583604589162485067901217317224447633306698457956,117297638436786294626685437540822718055559859381093,41296798516093421468657378192008039,8807603649198956252715678328387915379343623810146594992225557419134017612535325928056880683472133282973131625,289788985546274739647263435732494721899,568963797582318985507568171269584306307051267653450262413983689085208198057083504729533250716721281278829,3228691499240032483407235752816,14631063842159452608025377041753405206315508594,348932491227475346269392866984326144884,30506011845625926320794541882090357,253152949127201125082345437606923302019322718532497508056998824585012007118108565504303995,413056397061748887262861422279519664019987755993336692005058749335,50420795537760240583933042384109827473622100230594404563624856,34400709911701510600104263862723481,13350953913623580747783034438151907567042003352333113389340592725499038642850521509520834134811547,11196291815866810011968004041531986138970039196,41216362206317806371462094016390045,19472836578329906291484768074736544,3169277634155644630605316531105,6228353280430229548010373537948634637496832002826939568554638815011751,12359313232959697640099936883613318500259034920561497351080,126335341539640236102212737475726462397475030678141682877510147478793837905954667089404896,34400789148326948323602030658855905,25962742186043669524162322023097315,38182514079275920025459694519975083870134855147208992385872120742898393594304561825589311179112370615043150652415]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10200594112370907307400050578488732511541265891732390926676989916379109880190566798833335357197994917866764725660513392884525048651536496472888031049752160216461755602499988164875951585854530752307223788136933514118205219466435947732719113481697409879824301913519292766966266080535040649524713327105822503123283244485980671312145439834110896641391529380947366213306809093290409695732423591525692022595745887591500836916497769547345352116042031238754299231907841590278456634553155525634620607572897051242649674350500206767157748559401671574175784875115102133904296131285227536017573954835668510379628311111573265341393957180029634918298781440702255376481178806502385083545080649658371156199797873181918135077821633866103824840848971482078611767782174167605119006207255910875184142119898971635293557364964918316260846590171958602965065591135647810285836527143410052610299259110931260994905405078607274772653932376652281977275074800492831549365798840951741074606951686317713021788150679021751178702103353743895574134136759679442433139848830314576962546653992818857799011698571142568273075316323376176031583404856499063546814766041401005688878732284879017914706768540082038178364004175000058431135884733126088934968579585480522255331833426001072645992314562696106083357041219216359184666052832304915964828921851250803368482626858844187869904842471769905367563615741813138217744477970858195729343701326161307014480368171416081720423578470417408867654406519166242690996521406237640894558956933895610271883139878977525712915420164916836296009990255099793882902747140077358830878913045498462742981474492534572687708006595512602417888283814167825194029341829605394400301075779340190464670128440598524099655774956755711419050779241405352460407723469836227027225743864806843150461495759458915290756272501626085956553279677101582361559893610782952779603620186538356695049003802013747698149188261127426048803022585394734025280612667208329204865349541532662275632355911542352752243239342887002381195888720519455016716538830183332725985762968409182829867340193399066169222522119227883282042471872469124504956283339144433194286513332794341934125301961112099478450661917452049444204713403047190359776879199381880649711626471637735227871114029171782560539193522223561940767817466176457343125766991024642757898324021131709887885387702614421433497664941666697748193313400047121843006786552052530320949347770290665574439402576762817701379811969627010319366575043286234644299349654693047867952390469690066545125296803402556880821397478918976432758760426529349597827867037711079569257677050826790200750756819802864990343286478135015458805138853872602722990669370142310365530335768068449795582679757842290675913822698811092302765218803574198613541232225694420261369541448507436083091691316362668536004534762463827320654100188160292768159721052980065615903995192920714387067812713218328490435401363037628278876410293104696552092459960122998142047599931578283749626092700730300009748318924580835657352801119266049113717468806701609391254115143911772624273105709702708889832447918912290169196019658723889564750419635454469748940714585327817711909766785341267190048076760354876571956839048544312503557112367964127115521755114879916795187974942263856966545275360556382134929987130694120831738860814991069380927501139554712505468818373630566545423014423208211777717953270926936946097435645371542704707875656907242870398550597001433662056366748899360830524134735023779065466267916872538706451570606613326662102171014462058531407141629859970544150639036238469458073235447057302513527526219842810315294256228885413389629795896794791985670328059594)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8478221253777267213504952207964190129570981634900881914814218088040776988981893243407349876073516,447606166437992490392351740450328299844841674001001433064397710383,289791906777763158809924318839562708017,12359313232959697640099936883613318500259034929358932550706,1236470341270617987744703551431499969523431096589475555673920445855137779717030555011371762256518656599099,15421794633298470243781085019202717452149765340556419826542666824314298035451789616189,34400779250852148744550669750641726,10073614885225475727121369046302278409374335645731323906383185254905649674734958266123134111438334799366628416,41216391921714895130745019278206017,38944732330706457938608985564259397,2177945404801116462586411520497713007830088,159525210124318249928573527304909104201,2308641084819890700932639740295612485346379,204715715923878002532706965746575615054,4753999269073784576075235337295,69453655358316969601820412335910685973675316658336872558904862091955896406022566405211659756426601552,356243407552692432836389369606797599826,200728275761249002707384825279825781844,2562385144524212991465819502044175503495648976429443366225055978179482085798252444545378990849258680171363785756343641178,27586176753566502289896292148356190,2341300876746955265890076960502016124560480,69453621983519533337785651303506442910766145605373271695518258549185247218704222080724353175708509282,244591987919674398055284643812219462755,126335402425901581114158716288687223049092997373759432635284464542921805510708354251269263,4660951429520917401659474896266905322920726650072724565817317979845318091864731281832884831139113601383638163,167497575985478037445631721211962860693,69453588510943375198779645941994249925227329934234623070547659205120266166373941276309869713386742934,34400779244806634040559831465862296,25963197756447100751516811624719529,265863855068857623359001335084450587825,921570136329438242433468261916099306944085352131808833627187750100,281811183622982011441178835392545432934,16020945858162050414479072649824947604205075088783720860666283298157018262130065200487637187339624,568964071288992017101622271293001949793654487051571719550947742265459829182209702601433685436815573624255,568964071288992017101622271293001949793654487051571719555698113203179631340080792093563603514650485958084,20991069220407744675768299012990598141811205404815751045334203812263301042060007637300855183900341982302414730712630897518079]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 304872143802402461922436023339597573491644848901020425096917130560901025553975443178963103039644988124632007767181470305179098814893064433842387011740637527224545261527877947818692437285208335597990713984044100710476294045607099647727831155687600964565595177233832088779129098565984276434588853682240006036874946580291129131952120543171452819109958561820909224692826413742035705433108746431597815051629275341826340933940170309706901849909429021041515134291667690653964681192944547276233605314406314377261895047855972613722499929168626554929567219022910035293938677073705594678248870669964539855101876353480964430373605394197288248468879952946414943413209909255216886073138117922523411295579615818576261939202187688559383550699110571208813651538111034677317983555512680371557940264866127162128066756977542284295497176116130438319971574662075915447645707364596562257594968857905094518036558733406379525182973061261574749666723928999403888532867828874868455681650920794955143531542912816518607170940658755638922901264802605109156825003927718124446849237360588075506549176453152732204948501521895588653670226533827612908035031661036444415066280362335195321916305970268410214667729946897550464507551081796022879560705734623870076721191819173300983978791625392926708621512335789538605127943403117112752021333217014561070962817895973123915116976839493015259457159940778298575505205759832780705852935499432877784826660837139235688414398004340899074681261169903530136558643737595632608878828094709788807772220847033629077389089353264944594179719868521896727274183728635231110522320570963154950973887189567728453623995021575986749431747398065825799912103863574933577300851522903109606085720817723101146053256683646626694921736228900300000606101693712977005379499152529574701244959326301161078869587731932927804704172750005706567452455364386590329148569714761834586635402519736740372879743577282167128180337978766566075199930054341572887680830303952340262745273069314274112084683829601680504433073227729352811726043571054504263191780529824563928844837098783784463950287563144904218838344178599844456608161216740738669299085591684559130557109211431029497395914904755463415489881790218677576611801103233024192801092487770196127230891846055731126360109832751395787679518457296693255133120109637415332122249876164015815869901300791005113845513580026862988276408955603566211977253110548934718797536358269479216692392633573442745980197900580556084083548293577078021899882966865842543788690961066001038961921490682963385031736213726094045126946286821952272059455816686960896783018690150762696558507688894079588981435808383304332005616449216212259361490028479918232637908944719084954868885932227894531071398872132292585510483261499635730185726699582499211702202547631293609438888098230222893179374362014063973053406991496292083868966214616172808058018499258124807102617298812811385299298840237724945458214280747419764)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [40891873363218994328232226607900167,1484751216127785373920747068845963134423286490103031324,29856964820279729837040461594142253,16020937708524718350812096280282325998541443258839895257270542797141568528825777964865205935318575,116933601937926906882782451130246118097861403420471,8478225339785099284375045765832095590139247284107978933318662748206201080984232101197356902492027,4991675297235325636392900667260,244591987919674398055266631612733237118,289786876145964189709578563828674340735,26611719851690145459447255248676736,26611551471292030678585439728969604,5877887139399834095167569058277644270212371261613808637725921553688454,26611640619901001400292555427686280,18323798731626827886821674861587875838299739907973835242900665538514161687394928047936858462398345,921583801359314651065495956518384289653549538930597951556893976459,281816538773337057115110561200664225676,218010673040912707910636591971207227277,29856964820278696837386727805331343,343615579333458902830439810956124039056,24345952098992207974800311865925354845954008747097427880559623560290267061360599541650,285804384990262908855224656473099806612,43486635129164976250902078178895765,38182514099434170919670047696190418967889904541987972661473148401140481314488029918510796844267281024646289401750,10147387598364348356927987780649362404482750102036432013547416533901536702066238246161678184614790422952978327,24345952098992207974800311865925354848511815045610685586076281380359912127191986251673,41945241321511058780127383565477786,10073995642652665999293735171937703901415918968181085735750725535126896970368509478615919379697592158535853979,252563705030939839641123597313348872092,54642514125023139691639922715373495692567398758354030101112733,16020945858162172009143295409087664585534349327411038521900782705982974971361191123484956139759519,281815158995071367797147947480680507296,1238694775190960484334140800852045124157593126566249866490416810892861554378972927995199253853293538748321,14185323849530064705952744383585023400774930540974612527457933614635298457304351142109418868975524,354259625654010887994886139119634032549,2177973983284185192088931761632634967271334,204715715834672573900997509266607876007,3723877190198438901274415638440,3248500954916242623680628402090,563979396200002139591613800237267304532507443791487163937107436714680005933114036502466259330631887378405291787921323,14987886706212224970567090450530900485863647150,15265432253485844226364125214017118235466173884920012128598966267049756095468427830479990552845683095173526799492600465667981491684091823,8807603649199423508030416670227372636967152561335183595639671406249284403542462905224728089731517740262467504,26611719851688964741701546130286513,2674044787859239593324167931826,690826548481611148966382268727297865841781649681209005257154116523436481398706409165556473011489206483980790819989430,40891843652660117640569063149840311,5124464893285100499112581375749519731690641574300182936971184559716587763424647145369299335282821042780873241153943742439,24579051570967281696454595232522362823429928485437404918893018605071845206362458603791324622637476494583874763216408190978150713731950591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 32307886341459401678252349129854472040728106859432380878044521998110374753362108656902232384150914031581611944874116400045404086806414289618738804779856348397094631719100087684069292902622094721577502494935301185017431001698908791482636945911614933063859462923646631677346217298236330761783030841024042127241437472925316504463285879790618539390016344277198099105274719727711179014645913610437924914075703098818192203786511655303731339530838140706702962326416012978456203608899451588969267097181668021644941077694432339984817707547801588446565374193578623890887864291359946992439059188140883695741795647449641214538563792401580962823206369846851754385761901904932507620726399592447371049739681441848717356314650736786504686248358036558644644123238291748036222690062847244084407131518354437681791843286294847382026467234082172107583870401818699666682287539728802035060123729324275128477522589236796038457625707984433360609848654209883780547353014849348688516048677842662907521705835848152497388106647412044036939611936620798525938002188562491194611541415253097012191330188170066418174187767553547739039688301878703902853987675558843428431693533431137378241101254347921880919470039256641560470082464995932768015314257137349138296696449442131676438856889077791185212319495857109767293256880396400640126456124771834278686542262247919424071715624740907935828129630097583829860682057253770506896053840899663207729863172019933565015916588382300848234622562844800306085817011023340225681908117112750768522545048736396280294248073646062224554920048633131391747669901349740514955283936162430896946940716921045040041096142452386582781707317698997065977492815928309542806755075352763281721168138167517402218798845081284449277053401399444873500906401146531822562789768000375604389587607765904151043922020520363341981572657602679053834426501232575317426197999730120941506816323249681214965241695783368499297208024842067295755539724297777587379392861258597899506837324379359010907123625989817923835185793728439917042740094685754271211884831568770674223514163011837712688332385403121508592478501016778851247340918494391520182872195904361082588956144120703699059583186627391053925652326723620321521531424962929496292423324959968946544105623213604980367798920639784742574636436667519961725948137932856417794354685346970419916112098966213011415196117930241424361750662459933016974814826854471336133550926371757575338603504963238570321218527640852434033397361981189630009183471083213997962810808703806736927780816915806576423730380743826763228070135020403387781317894087749556590513643906514756779910994867724668798174132434831511730001563610443102594298530148781571967077455200208295131213503980444983459726176466868838524385651488729171820475808413189377952742423534739485237732883152620024095123739941753186248665048358322567862575705788966797024548958233851829396289583857004618679244725251372285226478739056)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [666216527735201218793129701720057295085885007222834197411509215271830692452367166610840105279110116162693945270315017,16415090826825213277939922969126644033258301451,30505942512520064722319259318626317,354246563187936337726579473214343555087,34401432941222511394496344577288209,2341300879343272075559443289185064362354706,3308045391662868241930391070739,37484250253796350409202520289421333,69453588510943375320240904107131049753392761236056618515452806905729000540096106441270166464562833480,69453588567986350900782777579211853251317521641475406320591183766649590877638630999170375397744420937,30506011848043778176200980391798863,38944762031595994302880543442184277,87584989749484186697551927045738924531853396976338369576708254,8478221253777267213504047140366522963777027480007151301733015703143541670169630016359503356864788,289791906470754029510015992413751486741,69453588510943373013025154173882556120906913673542791431340762115308114447287018275072469711473191190,568963797081648124157179370269396292990898311807008291639317637776003174832351669467884868721809901594912,281811183622982011441178769421579331873,8478221258750621305665860238765367297327433419764805490283293431758806695717399616348477278234914,4536101270715826118770638825763,61846091115797093430004476394898834823089169921600185867659904880554748196,568963797815975158644947626012898957714824725874973896809674375042908362140459508529217944690601274485029,8478221253777267495119454864391666321055876386604474421445259424230104294409054458679557009549606,26611551472500956390102677898504488,2971917980834009762548866194570966167540578357096991478045991772019610789201357097,2971917980834009762548866194570966168031221974054018862236854643986469283789842731,60127351070435823495403792425399087788286290308950222536135498857564429400262848317750662066914522054798228957484,40888090232352581692431310604208813089366461693080860982384477798863353235117819874270319036934665718915852773677,7339764534965777740599489354491034212519690138859147825887638138944030491586185393057162697680242976755919150,7339764534965310485278783255053599583531041297477467284019194170569976426708796661491493445934697014368512303,7339764534965310485278285931832014803807969933119483747662312028196446973586584551962066934625777579154581808,895967350459632627597082762743985727177240432341313196476529568247062159069998667251715347753464783546673,4912451969686253841373817514290,334955235183432349224397296469678596828090054189718413167693642128288589702101517287353734686442015407774126974282035,492563259969010266074347867550361539771182945214118826883366921357962302067483279085295642351024567053834069603363124,492563259969010266074347867550361539771178421754214369840200373120518783731350440855498224380200518231752079703124277,492563259969010266074347867550361539771182945214118830175179505022503881515192625246167233617757399817885192718231862,60127351070435823495403792425520534244967426583491630420738876897274628827398681300194138910805304273318835235127,492563259969010266074347965331569787927840273178693923560340466176187584017390233521041324684114846722002842940451128,60127351070435823495403804361763875302902718400228042120628110089907485250750604446409254353945083963467647527225,334955235183432349224397296469678596828090054189718413167693617608359935847879783553801300281495077507948172036647226,60127351070435823495301937145319708610942913032393682424674164879085430935093674713607168454029786890038832900411,40888090232352581692431310604208813089366461693080860982384465825145457087882956468565879167076700837550535846204,38182514079275920025455618457879484912270390762119785963886193879352838300059709858750318334746110301048326433085,40888090232352581692431310604208813089366461693080860982384474805707999981430637640844885288268442078605075392830,4753995645838190659735422773567,7339764534965310485266349749184534743098922477642107247138519060126874926901892724211145654246739838654064960,60127351070435823495403804361763875302903270580395451421144919034882849673506934751642537449067958645421150153025,1366734840804053956537292051786639048026434,63885019202873956660026973316626814546703810478481353311158009047237666362698193328015196805534591219771430250819,43486635129164976250902080594815300,60127351070435823495301937145319708615466372936844142568558748145675641009681053810849538497472433880401006668101,40242836246231177039593454716758342,454392566466253114336618136773238926174738013853316798379911906509908434089653938133620923335706854509590435017632071,492563259969041626329061417460294267829153638741991348749025723662669454414681469655482785437098715558285427903408456,5659071313056726954894351014891372217860173571495843911906240391563001259075267799644727941861689941523631754147776276809,2003795266946496588842850656000175609653578,35537247895951966520913191889480012,394060950054177144704482832312040346863886759166347549186773933398750724209574463027070990394396403173523607146047821,14274121330313343125339654678985121838117857614,204452714701770811705259205762442669762758859864429526880838459698239385319792356620455593812818770491639365683589491975792994639,44045416305794837118106820575320496252648829608080117966728222186458475767232556567211035146567347153805749827083840799222096,137395427328017941342563295300609867774393012201809,1075146929833856964442406823889741685151002551431807055317937291177444456860805840590225796215573589043538,2918345994834123685941909326633171965520212,1508705228632775590832511816707015457364425294203857237,877085067204037062507775235080714422983138204694745652270370761046,12357666999155939568527362910936229857179236700828841455567920237536663037156597022353931956181986650868603887535875967594928301427239256,3772272901642339305316588842951016986622380491105899056686722592682306341272594778,7339764534965310485266349688476131860492708843999421274839075878402795704930684806483597451657076123384260955,50421923454485260590669606034873152918257403989696506895640924,22124517204281469781004442167215627727972870493,112496354532402129203304231190930091179697918961329848215578974,171946057998943107634484664627754528568671144678391114948771411265955486253869097225810806148242256766958263093935276522038844173114201450847,492563259969010266074347867550361539771182945214118826883166054102429928283040533823752997025709291679611220498950497,4991683760158784831758849026402,55467842586212538371169206149077017355314698956703710739735340151231566939068113358688416537803113731105306552676,281816538674301853677060103835632281957,397747368002151592428153191,1137859782614925112916348720929153549349040468217734391699729992902539040520634289902975160680897897933160,625562165903623278522980759733322045215053956848312867567318295824367942503538617501116396134558464162913771713571177,25962752094399687247799226938993004,4150382942556748810062436238366846229323985824367590278264843340476959816160815469,1287211731689061386546633809990270787535718814485588334,6770976878199772750386865984994753095131188837488245939909099139420813826053544766237325880768097966167796080,568963797815975158644947848335519544756253004684758410131218201881486263680743098100895764633933825812849,37159741609703309695206128017844595,575683852328296263029077746300196255083057752948806589771741048300862208493224579267318887583633209665908,14317775400160234294262381622154342858139019645,72151889094243864628509955381298320507296706519624457939436682743050731998688206685037245462543841482394101197182,29856964820279730287382827313310085,14318461409410973162350264984965399331638520207,690814674250312645012962116346107126507596670352780309473720249023523529089652008890884676097223462898623587826117012,334955235183432349224397296469678596828090054189718413167693642128288589702085180410022453550569519511179209329453475,84332219898752645305340547182776077518304896528897450625650400673416714424615612633346750949647093580962527193509,1747775317402332715738321022770322222098880,719027515827586094961951997216645048013328293303726243415206952222072878426604488668895261010115613010380,44707944967666227636222953763814265421427136692497241794186414864364039753010843569080995556614937141707378607412802104699342,877157780488672334828135834133506958712728154549912537324553841103,2253121446006623778986276053477754340736272075930950305549035083227645710810275054869543692763,117292286481190467944954471215305422891079872653800,30506011840787271275027462660729321,388075666171221991699360234,48253119776417374165425546294053495469703319878789124213849274653592998784482307475836024827661166701339893410286,4852200724556402253678710915856368369804353727357494186890224192652379354185474153525994750996706410463182152202614581748,26527614700995347710750447997467617580179953617665706097037202656701847313483832366876227430148673257957637748888580466518520,98414322574589112061609907810082118941199176495992306437448351953289726937380325460744650941801985418148091236454084286758263431814010017700110760258047]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17894906453541729056165091389944426776559882783706948268680883573094815790107830728631467848318815641792384067904551078226279101301289650262010595734820217870996625171123043711136740686121329522699058688690038088237729405299855330167922183578294729253022808655405391823144853741643756110282890797761044875492852268256429185563119423192127506551791589928546597781435765581720728330238819138739416774178469386271493610777905533529162052292435801662341836122879756192280299167319729414774508874896918853353638498907503169394726341313865490207473686860502057917239557998288413733557635489200612844984993965835918799706476168358891882244396822061451525868690960450712157421799257368306172273242051846819488199501916280263872392127737293557228162674662348400584413144813493233415485303385745832051419966247150817387724826159763595689809279468957053579982043392571887824453757964029343083849579136755265961773597230421416160194977975844586916273992505211784121198094619082254347374316056628789062041904510048595822626423668789222433053893650842972232797634661803347632021963274062708869131066471322100649737684800197334118451519990915814484319744298914099260580385543634318716333947693893647457019969491678509378922500991120704643557657629755917228024443479805020068598944948429837606925844007651736803573814850150218619882746838453603772523090214942386131692959775858165057407761207418255211949835822570602252713651521389169964144431300495212010058494974790292861282882829250729056933945633715921438852944987801770217445049953082625704767441170909132848252830327390376530455940359807226899870991010662759083604973406629731298695321330326890488777702008550056143004198226746260997829511625231315755927312440791225357473329322132120558797586116311253573519021192454358357228191223293086219714010579970535195696918197424117151966546499499146585632948244496230006168906363132002694146105161314144862289753662022182589624937476802043948659997483462245584726562194726198759111220469584926874983650935785965265323737545506848493729399973695072813384263314215790555979563897410740341652822440564165492325252669833759967041480832869271589885319977483218667247768281085698137116151427584033436115783012812163476556483012909693913193706300665588255952599070145442069773932601875655338926084055179842518909377310872265693648469804597598020277267171307476499110179581009327315668175055877745059900913324641772622139640644152481232797774780163594492071009415981378070243597446225827413969455610620022260570055216963292179290269974199616449061202192284445092467743234892044422523126625722095033030005135473092059174754081422541658096833064104215845256005929959310999323231310286239395349791548458164335365493276270246413329219120454381254267596525316769334094992828498181052060431104006773941243663951082566416988346200390864485422798397279362689652543916001452453675743938322689616265093076624375011946768878511115640293021368742586201820316237382728259622001634147383744696857837838701617935380928254943699474332107972780603288201587049236114709846225154653308671277333923431848581577180571891126577204863914152573950385542614024395491124322329702734623211118101987183010845108996973302019851861565012432565459451561355335184924651242434968435288689018672824436918772)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [87771913553172130732660155910234991212564488928677519948145303671384449957400184322603235558985673336,87771913553179093379697956869901944181085838131370315276212905952981032711990897904786516478823345138,26287161677905389708484789324065779,184143587934325386236873288622923421010794620836275776922989281956065600425013108757060519540425595641199729536160948561880656885,70273907754914997984717939052960973258260482684224616150271353415221260761883241571159759422645971958,2285714021627975556366571184492304391313068630734586090622398253420016848002002223718499920891,199442039594950504747552676833840280529129533469405226043906362552482427299442050770709502,18912295173486241976907161771439124674040310783]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 25487217821688289783484910492337592028404238217692761184951032852341275603259137121700944691948298004244623945949368308135534948543922730227945088550888933786250804220854979260074418978012105937518999808805860617945994238133662873537889212921452215181494185040264062995240676569030548645991209345580537643676163021723654934360123227096023811461350608003911243711796613211466995116744570532298151772766821523794850150228399601646956888860453854480928803340985771448445157542565010363039586296107347725066909996010470902383224623011093117061463260036055378798664570335094602886842240622024389654430502814953692286214074912514465185959559417178934460484539024643621968902540374589159562869323789771315329310816429442580155390423365001683595797058543333473507479247234696132904325301482773014698472661010614254862998479167272026795035422952826103399053023753698609479102633489724800563502878563351630892189719749363311917653619510201211427260966919035063921482105560048770651393000562622297476322075462710885049703401779575633653632246454388854854511387396149333037237503898934071132589660509633972317885561550849663455186902320663463628915486738084952094608504640989589014311946757015950190772252390074913588373633395215583576765811600539326571259677814294425183499700162043200543192658725277374232955486521535173344451581071887274870064292924444509244062477623972999098502735582192639701361163541813460461405267535040497016410991450658336436267150923719289229803421989864567770717416038507847678129710779558332281075687304301460559227251775480632994914941870442449570710541081564965751082833402149083952259680776945377839164135609083569805276831280096146452753439186617295383293868379254905772612697999035319793518497941450758152406275275610632553959508192655969493405752520179565836867221039980474152249269940257800796246585159215365794721636669384227603107129251952086393553747760794301457304877054033779373617575878577680340200202158022770002741026222286629289675752498071064086315438216384278100022515799648748068196517811979902460032500912577791638698745321017798330189916670884220269263160390522335214602233086649530513803109651759155715066379490681959539230380305094616318221586721197477388083583887577098868922937454567599227594699173213318860026140881420469252000538423686547310982409208975542888791729198588956168350191652069644234779259069083141365250599743827925818834149781326389373307361816483073162303105674281748701276169734887381970626063185982858350568095574526336506804190307965193932931710130783110284261973129907240021747180148532019147940954062377942497182063383334638064488868409222712521085559019834013886442013329602701382798321785822427193436635279878050420020090664217971593428541434034813730000289747112249766972884139016480546742438224104525)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [85175587790635749867936936883912820441653976294671756501986307,21905774932366479032794878293683204,343613063799636626611550610004316892165,4328075351007128571951683120134,10714344916158707364826679188261099097626597786823309000989660956104841286584987069001110063787046,1595471651815824086181754016966977393485680878293199923,568963797548903444864735809373194578442929290319402310327648939874519519554433444565577445022470991096885,9101171472046152681887956761727749021898147786066057094670794541910180623692140648260196948613092790551817270,117291216067222273152038485478173014434154536152148,7871244345200421386330823908793625925208124497295162059867,5890273409659585289945220358350368716174830482336388068901693777440000971322711221923251201619707556614220944,719027515827586094963409072996370953339023029767446272038891820635478738846027858114564237427345331432705,26044981025994115364850001570606346,23773754164970606997842504385264368593437732110,1780225902381742635603693237380340479910581355443561722439278732203967357765724255397395291169984365888332053582573879846848816065907,395289557171661395519267733122762050241702593419189796783567108909359130589921358304482954910243943722357085442256277,14317759063947192393405925795826226466360044963,1780225902381742635604444789408573642573456435878079970314854990883818909159732740119118972478766231362572463562542860542949988609535]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 5383671454422248604481027502613230185888874712249922883791465943800918608505421028742421036556979716567630229221120238208111001557103637035886424782190035300874355541274436115683163372346857601578188382548351012024835136795545319154465771233957903796987362122089869193655651524362033470332283736770587815796603504301788662996113948731612832708986651338238307777332896046864316042640637556890459975092477563101184474966827161224537525694328704240053016935046666092844643934913613881765545404847743537942254564432453808744177659477505668872142649450203316562914762046045941607713361409695151636622875668112891854897757338433228025294540454556068024531668056296066721278693318957502351528424954117421159278552631929495843219872888266477047547123456805688194619660132118038884595918423602815664776156805065315505396004367712871589146814308844192676254211999895879815780524299723859122438836582155565407646951728813335680306076919300649785585917074934261495483893951470652292945667240532942654443091115679151234598818333475105152903445118079250288803150449463479911149371260684980645262075126823095066034893852635358630621072687026524746569460028385053022115698223410728252180548255789504141461656260246257225731223791594598541381229759070758872889073939381076051400921398094347441586932859228779660323545058694019500642246664481063824955358329445531806250342931859724820484513092862331247989788976615409389152380715566371180286632457543135491636504863339423852392534322569271273190245149256702994703363003876553159532605896797408454223476236031783771433456833416959642065685460510473888944359073493444992834556190370895895906979684683828881169781672790012845213685643876281845320713460975794155104383129985626732964914395172319776657772754925476566515235439924665524325380576865732149536135101974952534849738123003738912901953814120680418310103421671103522162033384290857954650481863550692373430587520365286226565939222102345391105656604017009292674442462426874872826109141010340875273508872254782324248815777576959736638130586358271767268964818361002622402781915166154870335482003862184044858894202289016392295114549273490579914879378498455993261106546649868002145913086288830795704868899828872478458438731224217455708592931903874408548705570470899655085861458426565725573123712365964049419219240580376675173581311749053568166299735746211492786000194971729706947467909770061639249088408863436676087027082992699938053535145648625710429372138172494801514432334035295873332923708568751416883209164989374926295432642961611835006904992658280555045033744005185231852225577314532804145072869331400195462224818997188205459374726371548144928387574166320916136905730227635350077654586662801312321137750761884959017600853797151098106002734316805678072040858180122011452199735666442021350350846895277322420758)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [7871136578817914366800820766959399469535894042120185556709,119468937972218381230349566830483369918253333399045452243830513200658278062121945021884867530975382432544051641292386638531997096439695126370,719027515827586094963773501279359044929652689245594434258228915426609076821068463397011436674563260395490,48253119771931322695190504456079530801178842518857846321686421130521317831087009316037774867864311932375584059389,338309053142460201968541975554826055679]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 813205481296443405259557723539016989069736076718713247642631730949835021269465569081116562818026392000373966656160930176867828090578134960159981405735250758373981857862753962973229083951157240905248488163596496169635699305575692980152083664467502255658191078670348948665826497487943718614235824454862912124581912527558181285379476924433039269553077905867414013077772249300806391426814431423227128227935002957900390173041603483191021790222163054018029882360989586236681874159388736485834738183491248592321545546521774569703100944239697819607014308140425931227036692631401038251643373433005011295479903206854342975017786507567006603525866673146718704570995285881036132907164385296862305449792560958075371265606439504633317742404863395229222968676416785494256352048065990947005973838894308290211289508422878027981212544873225483654313152597211542160065373855614594957782631859013434269104967394330407686572123515235300260324059897080135613364446688212144372141337477427295334476455942269125540099952928839140682785292349877159957059496443432015442118638421838578553588003281517957882601808299919310179642237770934966605285982261801254749455913162840394112951547523380400659805073495274705867491077185047498166962707637320813252904469576828837245108932369442171601443298455110558976749884980635998503249619653749702284264961628241770770836546209418615624739112154764029133031948245781851499161643737351095221346381331982916814888687782050318541768077143535284570440881514989469083422444239682440323377203158769671827422706211440894105111594860804151942123853435077953611712095121219047775032712908080937952202347582859121698486568590153542421596700313300726640251943069706169183862837983544408583035125073013394328578117869316065426374943265189857668823885245216155075244284716743594352166116886709899031485571844438173436064695829897535180216587043986759261847809416129118692152184625068454362956050310304926628897866433407115662566185405281092027187991057088076205594613372755412042104694274402236292288907489045006489882688311074746433936589282737195196114778830096340258936652611651113744208269040814176556297107044657440941920400046687429630315186653587428179130956336600625433193731692801600363659018343389173044790787765498792239531100743944625047186691131636394562536724613485014053441681983668834187341740221892540004033987921128610264973401281360631755393267884512593815618323104549175915532169272182107760698216568604153437309151192607696119160337366827195263623708228923085187000048077919284465147087040862319744999300492145074546793865211905495680995960455921055160882724873614965331033909518411568172314243538027437112465664488376543556204965363477934433030596890238519481039258739455159263778533488324030616)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10714344916158707364826679188261099097626597786823308644177737779614871022013494706627325968101710,1238648296012926304878049887123107710624282225099591922325607047814227402163696021870238852226422953259343,4035078225666132099681057730972561733805582562050039747484092383132824896221544634495980478734460750054051914744963641680,2506665362241517185323719209036379768906756007349991906718509056908380108148751001323414989789283901961160735499659957888799704461649,690848945413002464754147336474700211237179509233473704584318200045881177034760845438731964832246515153938215631696217,26044119368945984583597532274799011,719027515827586094962012779730083710569299669133289281437224193850278197496477367266654056946310309851599,719027515827586094962012779730083710569299666521916873814707051369618279150754591627796203538856173220333,10294171509787712933675556227076384953319641304703574889351580854881899827759930434822403085250371749923303918,9101321535764431344166701268014723030930470488745042711488094878288135588955375328310978482370853553238553082,5538357121032570505956543025053015323001535271743787086651151897309368267223825709775671858313561081222614626054726332927]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1624286403093268470251527279732960627676894353736730185783066224053697934870185472216302076028894185168797175778305402913589379654033739221908378457057455043344698791562106949461943225365220738582367867853447940876568187761492259523970388663880246034709363627220021836399651878568062821578893884935923308270999153313154814548909711519157212025451050152753591196121745044736252090089246540899620082023050575010427818738257269059832929501411185064205182761037681758526055783520571168422219939996838978860589737740807630645394270066373143609563845360428347232583970043825347229504054788869084374007621107476730557250686790597626375224962682658284283854165942745218009574091072848895585619863771805395508161022589182573333993372205970602419068840376060493752646220717001976953295980905222736410849537419345445267595616415631869924580584548586787485100412315432523266529515814268048020772670596432917950913826011592500914534156577918429684667968171673017401236163823415467345704077918138036824427452714501413137531393067735009495120636537394823903666061812120518472137065342016557282981506567762189920311210779351271858801622054883544874390329899476108879827670870930557388348312734661966250959724255160543033005155247551168274808915635389699219165208527185989566531886127758346717579410911020170243453657019344919620808545198460806690224807901778376780085368451613902688070113784036922082074761643106886158500385367430048946649295326373488013606814625173814044118245857226489993369766691559277030116981888329936125365047398399216695464707787619741540641584737335234476120901981282892310988065070114321498630574080380168554259933019059694604523219324509740368881665540316232686995792821627423913345812844681734127398107220893306493563898669279765670218343664317753917352999588838224656899643617172490528507828633392591021612104116180618721065614096692913555056876789692076199708953726976175536679225499157995528421603073595668309748162601578681059659304623132634114560717748684146597222970907876436392383840385339899132828704393394443443824210287434233169591161064830984226018274533006237817947892746669241032040734624903822387134800312122378640571497463030320577601284866203559583062760801914161762852049297940838725480120657675038885708111465695918390892149968588407690962298863710865730624713812803028478662709139828310927226086707053333101834037827761879013191979709190354939975406232668458170796620108702729193542604704281395771106794633710814035008912142791316945996850018168349939860447507297633546150238509138006406447258250005452501381266500959532118406832134484627584269546559334280178497099011210037117810132918391774562436203268027138024256785116772005154214250734547061465524771385547182195920725083758904809372420539691050879096886905058342380882441568073928546827545014998610541341957457361)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1307903432148279707620444236848278698440746800149329592240191200590733501381270160072805298795,405140359389308337592717367391145738093465469522690814690496089959154474636921387255645130071754734052654984605053581,281815159004974888111431009471082803855,186104252313359596696378314380592460438,736946020677911906374328572157560949731901386126968792477618296397970454787755142059813364689793362735768,397747367876048603838526110,1287211732179710479923571814734013226645302157484765862,49455573574311525307772135821296314565232951631498411870724672269857498505048729242600459234376078307266379494056,1034939616672985752487188203836925731218169834485792539959513499449292620893989016377478984366,4536115777825301100790985241263,6037057321083417122004543085959448829595061042790914613361842204824313733034328875753998645440708518728545160,3723869934871985264079593452463,49456784548306564111158738870190316783436710509929081318929457753897040956829399170600222554711983210857104520191]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9403178748199800776125706501781718457633357232483980362229638936597498330679747453814326672354600248516068532310065724078687273927464699584879490212341306902481195366490566433937677041416970129658685990630163427973116515688791892532379691687099189247632403396710155230159820553660689490175407896354325924065490120731036088367316021763453749716226330534459010375990436568292602295340600406028825727890740636697725375305244703771089300265864166551592696958226446797750695980463257436205712744498972012006047701677303689316713335502516492468557451010144996291268005323622474101606532950878880646215301375744413579274104523099661443168240356534343684717393974444492432034778455052937986536765321581690590043005509340000772521851765423074347615194365891826552229007435655799490076605928760588866593505084156856815449048938187360625654002293688734820012522170809797949788102399140232027800790780075824905187896533522870822030657100881545517574647759938858645098640834766046934782603199919254835624176544020083621918987488430180942075185355915503544177565272207108364509335412222860607611048802934020936873835325574967861233615779871128439606542640680554269915580082372570598394686446236146834974852095871310533041999064088381235878748703501243464687357413900433136468261136026035740518632109125449106574057388636680624664432006495880484217085065331104556057165652384239054241370855560941888434908710049482624516260074280325354368652626493124582274786671209206608111234288987261611140025354667179196130828703698775758377230087769420395632936021139147053877418864827187417375285474647735942726638023957661427049365603087609063304869909826743478676347950472015985179753988628213070424516797540115043030441590849192075766866894442779443577820806297663326862836053558907878531986334427589078830693034600235307323048039847778686399899804679836383565995967996659560206887852969689482568677226558657335796183127534011001996034434012757615919259992110998633595842909392371629380316300458997097045645822071568993048830516956050350188646283086417256146734543322039933156206086746990418661438423076155437518714727139060468787528259711166593048706373121735799751676417166188658525887620029929068741647336350805532540644047052024524907212231899436511364536213597012588104022398033609699149966286079912542337231327031063691030239782859640124275967360135069871402615298340624401085604722799295704927949190147600382921839686159175983966594593200928511982654124997842067526647860219586792525998866046494734695041638710175442827188004173163655869556220011915886727319972951544989704521031706926034463668008541201789352350993282768339296197291574614499367643332147705751968784251413715396154758924210583879273541060747777958884911636643082195982795122602144547065951377301219842989399604088428258108327538176685257232761413011225466554860303300601045)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568963797081648111722702062992445899553743227321296622985062450195188139516601908335470483642810114356244,367550364733101961323340660517142541349,4287251065323056766639644388637139328380614263520941567295226702672478858504727470787385814174972182014185397224401384809,1340496007769631485000739367862828749017570294447984572250369447780403602177483547371739657580,4660951425692861331232375300034116809144278004776235657705745547286972345621403807693954088961254667858326895,5376637732640971327893898996010802765215825240380402550776746046496415986138992721036199497768860699510280107756213089648,281811183622982011441178789212788634993,30506001937268728167677502061065586,16054312505960861028048388376523828005883590009371255276909417862271004267385343634618011900982647,568963797081648111722702062992445899553743227321419291476386146388178294118487982293355466040569520829818,2384766726459776369005919728925376098328239102200433678036302363752044956448236576990251075880136252485012782292909668875279160948091,69453588510943373377349689260814937405652044628024390329219129275687939004694125024545937926803010940,568963797682402634609367730709946504322085686589806511509308399056855373393996634501165347060724837496189,4287430837427688348562033910807993816395906834657612806953003824643431018025110558830595716826355878619595764490959959423,9168629686087394171294854892598661,4660951425692861331232375300034116809144278004776235657705745547286972340969024692808334369838091936901215623,17200681789551288624370806341875085,4660951425692861429015075639390910772820112758980073754408182581034059056084618359276824135875498219038422505,4660951425692861429015075639390910772820112758980073950609524390581636366743595350146524724351533402114078207]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1195356574073076426286338362618144953134437321110702989916181232854739595589548539618314185386889440632083935046328734358316363579073289770799289461463465366994119928243333195233314238880531822940900409496407727308986814255275598151920106512907570004187283999568662171442925381380485367136278051299277484166554552509955706577004269062935443280699689116758163947166432279014696563561973461347491759407156834293431715725657541732480362864325947059188131767500920057621255779921428643585251522607809654619599386521366194945080846550962189179027601891210303696852758405208864924675019835835024056027730577195548680769348209957671711323118581391281228394973665157317267907679225268137734985974545515870725215348523467731872140100294422507856808290683800116553237572340127119012220947633327886006928386972465806768364512857514392120591806206277909857777429252939741092584039038736265806548234675298316449831218810984503287191207992532706004525901030598318803348878526110408583133366908830268430433007688807465067483710955567696549102140392841546290793034326751079759747037557192532640738277332954339594982052894501576971305793875511554374402857734242974360237857590832166065191985177008028197594069280530498986138595171235207588367477622989587755335887105065337193702918315571744240117715116546114906379771152756016954484084951593973458084103014381259075026987526760997954949379455200899482689710835138096536934756467538428959302725289701750539253168703753344039553632950738208217556020419495044831105409703283448948997120355020675486114881079623939302181270552130851985498222077100500292889531437251584859111770939882802492102029308859461895292609412145928838049534345464818998793665752894612922802063341459411001832279839547942718741422035478342067013971123198337730868964169513993178016221202626497931225857359924611431248759796683638489719815180411100532508362502553838065334652754612917143996632938203657616148993160394425210939227669502231863008435935085344017528730526409622481244301745540221565523246060611715796582633245821824317443161565763248182132824722864917708739009860446943749029748958681152935867278430277410189319687249717105970728538832419563709207314542149244176936957355163470979607853525979134611543681816699659591370808403439907596583908820312453810522190717502882315136460177260570449635015381276119817326401227145978304515998346714387993747951461529625865119400301654595189131363766940587615456352278562475796341344068856675811595325629690742154368919005826875068099723435704073900105619492992195539430854784783209763225446245390378920396409098512969732258339368633283215593669235275777664315250175266375126322607815894407659254655993917085936299508140760042954149086228436581428088465363658424574796637607840289971424777539895272564034714939614071784260290001849293181342625510343202049751019820135515021632684058261769965728170941)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [32534797560062344927824392198829937,69453588510943373013032568487642645541445481553108025377979454238116492230681931441264254942802196340,38944762041267400769707977877272437,492563259969010266074314492752925396997602204136234472331474308397914142799532083815570100236701243465732453646317430,4660951425692861331232375300034116809144278004776235118198471492886203097516893052350411830973273130836014968,568963797081648111722702062992445899553744873629911513451961852158960338727806838664314276030595272390521,5070913132336810622109997774714,70273907754908035337961753501017978028291623843831053994599325990343970203574360588014040368875157371,70273907754918976570609217346098216316245657250945419799477732196960784473698386847135859689650239356,72151925796941501508868754015481038084781850492968111184849506531854153865840152925324104882438095258317754578813,568963797682410783748648042308449510817198618611151217173786266961197905157191435466335483539568275339134,568963797682467820755985407918865027296474081199660658288808913176215717089773358142728856967341410465663,4660951425692861331232375300034116809144264518217066835774555311211956586083267548839625914256249046008182656,69453588510943375320018574249096557466977138492122141551355475751712505856885842314385934465456256897,625545331550389954319671926292982033500805492501849049789735240834527980020946506167747553202642632877265704492054402,69453588510943373377379333844911084684746032293483255194378126599105853389722039282576713811633485699,69453588510943373377349682023367486547515231668603234908948636699572984605073432575481649260247758724,4660951425692861331232375300034116809144278004776235118198471492886203097517542119174335436965659903740983173,8478221253777267480298067442015193306838790305492422216226701387028112097358483705666676415641478,69453588576129521452058211932730862262737072265269214676697375248554190105304988150264834332112828295,4660951425692861331232375300034116809144264518217066835774555311211956587412739131616238440461488461696841608,4660951425692861331232375300034116809144264518217066835750608606750468937023704228960109065362139697381488521,4660951425692861331232375300034116809144264518217066835774553849576498450435553401259332646356182496165607306,620619780107341599813061336035800611823938200328417170497819468968737373628614683125541749778773096528461777535612811,568963797081648111722702062992445899553744873629911513451961852158959009499811053747703466416396159793036,9321347339181466594270949113501777331625399079488109347162854821573231577949977201922761561664850304193116045,4660951425692861331232375300034116809144278004776235657705745547286972340969105822446748976519787725906360206,4660951425692861331232375300034116809144264521511892967743436129469490468032909987586439784322098037824534415,312791155337428336848532426406948740304976404154166668290465484225213428920077862456431189082036641990430937128744848,9321347339181199526631240429358241585044926604659321624348423060869389733696507367898195275152235079865055121,536890516939989891651416689360115198232863134356115190179076037641238802803905300187896721097893609879541565989435282,79967838809709166604512267734783381224896383689748695439911414061576177408708089166774609017994707263313236047763,9780047062378746573620262999631091161456106857040872008240063873595952653377794838789030283534635746472343444,9486479239532017420134077925032424033034146538427332024401652502154426525238468783356067908736539658593351573,9559871195243699708505624193682090815139636618080717020361255345014808057273300297214308502436063680563099542,568963797081648111722702062992445899553744873629911513451961852158958344885842877897257459140465715689367,38182514079275920025455618457879484900509814933230920710687477471212323116726756805921129384099737117375212926872,75759250501384472633430338871375566664392285516903466885884633052855651126686952568209775529850217296158699665305,2107400926287998789030187819113801326179917236435467674706453986648695042139992427503517267214105494198408090661745029605041276827546,9321351819491236721267872228466101648111381133290123687563202930610158327987696381310848939645842506356209563,38182514079275920025455618457879484900509814933230920710687477471212323116726756805921129384099737117375212926876,625545331550389955686703629282364486196564106643026887534369926643364861525446532737452796575813041484679115004032925,69453588510943373013025154173882556097869046303935074494521099972573805531175652799502783934797821854,625545331550389954319671926292981972792402610447815583556550652599562147445732785788387514083504828536506791829288863,568963797081648111722702062992445899553744873629911513451961852158959008769644308016981236961433945749408,568963797081648111722702062992445899553743227321296622985062450206075181416078261792489115370036276606881,568963797081648111722702062992445899553744873629911513451961852158959009499830866834879628001796662867874,69453588510943373013025154173882556097869046303935074494521099972573643291711910024395170618458355619,4660951425692861331232375300034116809144264518217066835774554945836547253357537997918417735185494132025046948,1193853401169280587600129760697154682794934919072372071318367172069818439133031596531864048283037395433381,4660951425692861477916374216518285496250614564454665458548857618964443648270191537278291278056597206614521766,40888090232352581692431310604208813089366461693082507290999356293506494602356912928327845547246765457327242983335,568963797081648111722702062992445899553744873629960625153401806953650061151476383927744720718810067351464,568963797081648111722702062992445899553744873629911579309783392002804241408833052886400399339356516628393,6752628889271852178293979417832336399604641071338741268269265609706833534505628501242315416058239502939961258,568963797081648111722702062992445899553743227321639970829886017201458070454400533368533499270987520260011,568963797081648111722702062992445899553743227321639970829886017201455411268222404718889300616504242452396,568963797081648111722702062992445899553743227321639970829886017201458069724213974550635108230624803141549,4660951425692861331232375300034116809144278004776235461546316316453198477083185992845039448371819380136327086,568963797081648111722702062992445899553743227321836130259116850975329268101851744773471345907425630861231,4660951425692861331232375300034116809144278004776637441256667602564301304941471029763318437127403878156974000,9761699073450826001527376432468674465929734337127928082317347508788331748169490648164697960864312842287953841,79967838809709166604512267734783381224896383689748694033693514743233371558821837956192356754640703023517389666226,568963797081648111722702062992445899553744873629911513451961852158954356552788699226032755332511969687475,568963797081648111722702062992445899553743227321836130259116850975325279687697644294392499224143743530932,8478221253777267213504047140366522961165655072385365980583014015917141559564579465233346324445109,8478221253777267213504047140366522961165655066398324523256970211495726829255740245481967314909110,4660951425692861331232375300034116809144264518218874641074345213636483157789437209187170124724188138105321399,100622011561272325788348606494550949329206959476154167477105430203263497302443969361790779649857533880,72151925796941501508868751029537990354701838543951529620531239329798123154847264998419077611707392196866436347833,8478221257755974832846286954454602801033791739563893188688597996877878741931080622323410527172538,69453588510943373013025154173882556097869046303935074494521099972573156494068335946049217622756669371,69453588510943373013025154173882556097869046303869216672981256122689355135014064727361448896444348348,568963797081648111722702062992445899553743227723619723093750842118617748799346566638714202294978986751933,74556796699002082770026141793591504172712457194763651473940853235143135696615245404563249706539075280592965842878,69453588510943373013025154173882556097869046352980918112936050818393223655953035717097380232327968703,1110982845708758869814038195179247975663156365707609800435862064238193038147613095725861719240388666046400,230174237153116894563998262073344110148849561973093360145664007267136165539625008360411076325188268353269330957719561940206991297,2562385144524212935463177637125724080578366701019031519920892925501158985708030338428518655805690270654447888274687113154,568963797081648111722702062992445899553743227321419291476020726377355171165233424731693230252368538482627,568963797081648111722702062992445899553743227723619747038993668148131159999481758545441742771465729718212,78915691732626489318417780427421758236632077907837766731616654373566897604283394876711851992901433645430812555205,312791155337428336848565817507635522791476362326764372135773114097619141049944906871515475348945119689951402728208326,2582562669242411154384093108911499998064669964744815039136403989102876443926769713169347315425702280810949272772378998727,5648984399470780252180428871556243907033323423261637963566890832649216831631278213882638462419433460152013159922269272008,655096535529137492824164497283345458994351175186421313043352569487353608871188306729792646526288941925709377236481993,463011755321714406664304176795145341694587446242902260534493193159278172054123343801028011095602812077784086610032586,80569065710899267910851974767561451503904558422272516737710712795447602484419828074375728196058138628172216907723,2562385144524212935463177637125724080578366701019031465986189447386029586183339957405089615086100132557382606697630119884,76360514105272210953628029806998254481239519287197532749978046701302347525629026224775694796745139324126127830989,69453588510943373802308502197745693846262936892855856327004038958094981209537560140774181011500152782,72151889094243864628509955381237612104414652486158224754848447777218156784967827324998126324739500723481438435279,1508504272357902779361250355338895246237699792581645685494130888371174687152880339142288304513039257890143687383773692997349624887248,76360477402574574240143222830531646922975232432463291322963185222076602848035092833720525512480801456875106318289,312791155337428336848532426406948740304976403933027702461951815444171351329064741507958062971640282854855594574198738,69453588510943373013025154173882556097869046303935074494521099972573643271898822848233585217955280851,41650803200400475261606667940091980740882109480160407872219167122350272549306053095935556248104204903574953142824052371601364,6752628889271852178293979417832336399604641071338741268269265609706833534506358687801133314449279865657079765,568963797081648111722702062992445899553744873629911543391919152958534123310556050393340087299141152126934,38182514079275920025455618457879484900509814933262186100745635442775543547753961662896712670805199954191904258007,4660951425692861331232375300034116809144264518217066835771562155992523704974652335659973200508558240771061720,45397291991281622432986998735946737303180781374454520509876389184153419575426619145705237585365653323197219715033,72151925796941501508868750532214753944915196388569281473710399229341972357499547557955100718547895184333060814810,620619780107341603640916986545872615041636633708230249995653341089445930892286488970096582503321209239040006352386011,84326733843337401075617744198789638378547892825351403593919321450513542274791135943772792591679372370802947241948,666216527735196736569114684812164871608031362819798536354134336706612809841982510259226592290243650192581885715134429,6752628889271852178293979417832336399604641071338741464455633238853711417025546555845104411377944628197177310,4660951425692861331232375300034116809144264518217066835774555311211956586083267548839625914256249045739747295,568963797081648111722702062992445899553744873629960625153401806953650061638283931022875255521143794284512,656327848222774820299548217286474946925759917038623358249114507628957029557982509225877556319381648885758088395732961,591068576128544786375659087868176146316057807506556610162821009530799092850771765182497153868626780729340654036039650,40891873363220322493805533695621091,2971917980834009762548866194600898818002180963221835499309762471277207860428978148,493794873331195913633094482818536640517130149965163272968972208826045258497233360000177680744830091636089752192661502,38295615975883096479219297851029503]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1229827601002223093763634899191538135072828585128795996697003041310994031789913717289052821860042677333939776720032572509282416835246912930218611404715882149063155105704377946540360812933952730269955509985848323112370450254494375340198037320536586897806685127015033762499603760486213276509069125362668242475281700911402815943957153985854150341375460443689384849466384731757215977690709132745822014171886463844335770125995311516443110853420643625433398837802597953844567583422096797669356082722296983905905029616865731209522981000309513684245576357047973837912697163108495655860291202690083809636474553761119028045297603171796193234059342730688998254905626491699454153530486040681122899106035700807742981928585271757418895550750337599586702859673800454554011295539969865090279693776598448489757289028351080449205167479370252975799370383856393750571167857883515349095754188256846161906632083060506800462771651584881178278715524436061983944338026085170659682333205475478784659754142505574448720873521086118996612423112465201601892746028969486963635025812238969642640445243969345451212187144398627575390869371514991699281812122257457360037176163235743572664279566254947738172619684751190813870188288146823583739846305663314929882541229583447239865996767474529060147778589798107627749169128503649088551400640982792476144372656214958822169542480170743091620603038335037814066041914712093868622397761348342815647005715767380037224587331053620697675111328838685301781836203191366807055470167360940919374586295693492592467888966596074274753386991039658944123422954561689019540216842740211060420523069617053478860886956599509381746813779648071373541473927533297552418544489062905380661643176748120910212398195659105951946941833753862187651858844563176294761172492199970160392991207562575952823072523373543642856268119454372580513070809644213529502092191548625003299310074201943997978377700986785007959350836051251547709200851094493819213974971585935925938781713297537620091252473816706332805683646615298172882414219553860683300417719675662487315552882372564658634729807366916968517513193756604974123235202324878516610577037618037978628666756881703328121238583489067375272668784119312480040288241348160841406134998759093195187778114331482669341071390489604425097430824171312595972046207622520073365495995093064438136657615932450710330826204638938084677392605076866385178778452932181212415103627751731051260350844011227242932986416798458008663940147962442586667090943955114139347928851852201131477911946498977155538007762385303690303051271988809208003181151297348058969568992594307295666250418897575170946275227423282175601003865155208183641405041379848497408452416015432288462350355508285677302587814315425897241202280506712023408645596866222781298605742144044940314836245917223595688717067639784545830182575681065148446906468683079355826439779093163818938040554551451483280590776746825086141413189147895538772904336577845677357444010636741988834745847829979717356558039669937850714382213338244044841683939299208577717408053772916156282592063207209383180180580124001624698347951785834709611210405015452581816983050770804806553863028990305328401309053234528798674490098242067842118983762507776341931824828935800240771241062609288291418075229933213389508852312904381748070715032603205070)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2308742107608379206514505548879554803939346,291097155236826205443608687619977366381496987128327740654442780890201929166838899446540758397604140318718625713929050949914048581,60277657795739363828300726562109442336417003044532528131430093819992663889469177077481328750595171464077008550031,506638542711692035825113686968466693393410493732865860419800521209702780254352,1633829188361960516685814818594094301497750567904975296832087076827054981578628969381906659479,74556833401701907201482895889620893408605987500335606274601838327001411683509325859869873776422561126894610266264,2308641085631177171886985717294269946149018,285799435468286850366651354326968514718,898207095201895988314749727928920027220824557045212306084207291895494905194026818009781969635373486291145,751345209099132725456177189175445803296589999266445531,751345209099132725456177189175445803296589999266445568,109644487562831274242234068369538703594286976852831681355443949468501001350040405405646529456569956715,4660951425692861331232375300034116809144264518218874641071353154543278271534940659308852265929244424116746626,898207095201810431808793835134315254225419682333844304358176394888024618871595133136549064863443362888108,109644420801013191209314257434215400900830832910326346435747676424199033281593900643055295935153289646,60277657795732801942553864433203245060934448847320748094299697861474161906937575591884650443949367145768922757577,271468585649819843921207577701215368800124983202840673390249969691632141556331276012769138784302042023981851989562179068931193310,10015343782804910136255663792961787592551797331027897112397010057696554936191728884138220571441975561661903877008672961180956945823229999365595707903]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1038634600377498157881464234304227270126108953807927899421636203684302049828892370869265219080876971998306278532707354068473689852291526992484691688655394173338267090647282935749085624271918537904624512637841692185896609922238038191167112635029938838680040892331018636615731783329980608899071213444287458716624763270008470623012353241012039690432029528400195055810919411253572946761257389851070921294775407401504586090301892384718260069221664003143043268191171281553896094349429606612213496569529652527390362183226599678118191929343887555551252147878980670540728452251914925638787674387380916961103223948035492972445432218440875749233561789804207703086640288435529283794977739070235497317398866732042255311326400423831196357110777958890283614639800714349986552514479804506674041313848510815650275996538368717718607854909094128366825524420501581275237945908062171739373237792186227665356490403116779174823755776177126698464167729450222472996467503942560247795125793143796030165776718833192623872387396886937710685933979221813563504604934483111395638006759913216076755839088549505573538363907059659622634762952224972213092728919351960789246024279764738950024486348645397188929794064544627528883609229508325023240003453236423333728452042510679714146998393171116231905120513524158369658329428582729562110644695274136944885782297809771613114371570697584179309367454367441960250252148546975120047162427907434862858015939133451616784692633374711103676113878453092150258915690664592851165156938111664923263794977036513668249505009455555586360978503280393859578300301965990936619387235767860753274404397263985374469769217346787309543092777603389303999436207612667615290863523704477312224649343418978837701683176667777254951392566334825947647440772254698214784877736138382687229923005062588991402777610039012774678800842946247220954120191352389219233128506654021408023250771698438726926604906766055819381952311963526637695544960484191909009065763430761117734405553417252656232063588268787671747922428001499542215764847735844554452564784841718171418630208746664883905680587509754669864755684771520926573370286400927610849523372636592453197862465623454849345611855013065950383259982026159374852799546816703307538228039639859842633396223404668246758574314651071476216433616598622556989478710864011030639393523911137877113956677882869524606547897472245838839361230321647125645546537167084119277171038820627388161992079439885734834785095540483209079063725162107805248929627932395114975853538176547344601254317773479057391027815067689985787856243506144872050425710630359776375225930099136964495717083525629076997084026973689848127248245238419613768658173991270552795984024241351687739667545852497990012699184903611733013700511252682101281059433263884324529381911292878486079222876133945946034423570530767132773190495761734191506798937243940)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [13384328711059844967820456320973047469005881742872271034109088344829481737909017814077231767599824,13384328711059844967820456320973039240879978439769123982065448325017142734750227698683722929912797,13384328711061180567543244315700122179272791382693267003014603611350002546796451756723640603884519,371894615992552173485908900639625330324843295756903244281175217711957999365414172047209513882345757442922334679841769,13384328711059844967820456320973039240879978439769124606611539789392645679239295394156028576775158,7483360263053263206419174913570801180598221446034886291772025344419427471029518548841147849843133920523691371757317850451274408972072496761360994273688050318335]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2682016711755016845916028400206113024593463940435921546771502493930188788587084527709156687500141312985080887571634149228892679645098497551546341371698284233487069999020798042758545764697795559354005626533341083111509933491170017250846386650525979788933718717910027962181702233421299395478488732658973752438100137660640200140938562739754179602255131967343816749313475614762797205418022000600885157610176668777188669755196294649429623831810916999983409574556057255087737566476097485895096708233258163488858482838150688393027151345283585991729442562181733208856187295827044379169125848716626909283429698390320814490710614231751448785952723116928217871503140355542033767982094256005860121010855453607886561276355278330751571458833759065635149978867961326395893810422823066865272974923116547101179882575364759171125000452097893347264676668599738330214903889874161047410031067796122498705556055262495136088933516252879326348197652291967691995768733300079353296511951184267236215693213613132634021972360081540806297418685678435479323271709019561940844878750251026317539613094838561286134767929581131401619075769429775571244075576037596145321430748693378883339600519613946023347283950596221838865394659260820086599043764871907894513280760530955177498175528531969829793936809798732282058093124379113969523125391149901513259031880831365527079030992927929678892309061344708541131938422464827889193061070059563035707002779799746767659232409084586019141333346438295721499689557630179762263596259707565959206840775708206241139623819666390963412889968217022182122004787357460404517925509000462178548448549777674025720139059860366293496889070271890954884184047293552831159363229472808984112333421976228497735748250991488695507164692669088621604896588113799401595059147233086381781383522192598715250038205200631084501366790584027709896946620885684649411194387450275899169289202446336286273991740318607425119394715492395384719204496239520018078146077711450325561589900073211126981160407823683534963773855553947339320867161856179609911558183512215749548974232175965168753431409186383846694935399232108110317578022135536321970516239413382549648442117497356596120780208704817620220874542130638333320842404619973095448722445571652369103179690422035421104268876101475227717325898121934882844095144831278245304171802784678266176281483101702552139407158409209863292377598159715988120994501292195086954532841073816486278745745854073171042576831803822669992650985532075688224415502124384137902189234864707383911128721810338861375154809745201733852645387207160388962749897581496937600164566920647082820931903033915589453473927999927094925717396866844757815938656456941663216812558079217251732312681264263619568357190668046434331513980852727019421431020313302455494768436397409436311194586120)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1633829188361797481423395546993779204208981743135879392341973672487434509343404033062148881438,330047522103732358644612128,151202184571881963155726297013108693596860174187178819044721803357879473151865756739168247547396144162,60127699688951250031800173033344430655665532556475892195541125150255892927144341324653679480087578907186647120932,305989424101755091162730289004391567948451089355092427956585721177367479625347430083405752246469532871035309930136986298087488560,16588386673801737564695647776927624458032024898566295640225226979632441406442838160445500656761911,18323876140487477006641602913190385551146722322981076015807198285987994933639608607339157352397883,29856964834787577542178960072686824,9112354639218024803030412908633935011674569395055818442171365109372703283188946598637798756040073,38182514079275920025455618457879484913175016459284673235854841637998755892183639999410865921226903511080756166027,611519768203108530859728433210951401381616202104922448061422752836471375557339074543842804455819951848907,611519768203108530859728655540809435900867505126799440825477726034615674086390387209350556318103842700770,676067179939639165496759094240905208650516947211835984468620763946462527547852337524420792069753195931801820587998714,940335680038427814298484676389927545216034300489448809561873011673530135528242113535997054405794613113517544866724246196550091205552067064371061138447777279]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 20960929072405026235544219251305109146691570455103181471516844483260597342949769668055340870533788732974850780898060809239284863523680691438672998871514952560225043771142554609714189771814411156106499647968802273951830843124760181636239811592924236681223574927293130485587560297896694969874835586398328356263441866436628062128948450908610007111862867331399903814439603721044110650981320055576726728216114226854393095559476456567482086484161775103019275191392009817625646756177563998954212280306579178754806994937576547470536709959635093301776865993619497083241604686608651273032344249372965111219541769924033855103638468322767692350870336675530029776069796279669751551686378819619965086349664501404915953822728717753208650274607925206492442948642214515262343015799106128542174573879693099688077567455703440432486252044159065429556092144807553721346091569088413890380014520816805877425197643231128555786543190186939372136418007837017165247722621733269136944714070414630933299719409635649656091844482480897881437110134817702525660013584857279460566628495494817143241208843103131016234092931225926382291343186187708537803181385127223665620912720785678335942142103903205746523805702820947370142502771764337600032408994955982186660816426147299540923576317968531260974660057275897453842504886275509560088453962764055246583599054578153865265752846985456707190974727823681304752410789838980440492248909256248173232693261874948401758896975022605459075476157318131052155185993078659053168310386811932208857012637151603743011157145781585874123277380969002027212318518567229856471034079757076470873783951323283148210377158384023991166378148178969520747201579949419665602017870175189841610762055718644081403069376163224690953429215228561993923248857094580960045609667811270086331002463680574686185994612480659454050942315753708179947250823354047167906168774896424715926686144135151080041207440270998234142427848131550848717745990729326545037276346881485835863620568308427520037382773586497234128200533565241091853740906131805240804122785814264416355918329142689054176183397154451006056372997611598817307122724527517935978041097255749001374282532494797618725490616394931009749617821404832036009881046235119747777354199547395376173586252057921293857811423522809412567302004878482770471669934148913310697370448518070668325125885157961949813901829043818368236988527726828405133335380575299919966246661309885567568116387841309239500552939464631220285157164510599142858550794746450968366323500596228424858762896616015589025176002005830223274006640488243741881920073154878896086939287840252655634283076827643888908415903334848138617139764169594072387396033858113127778035245466151120194209005506546350645557899702307587750365808676426029299629623044462443963962777608077261529339379474691441860456826673933855501579716116)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1780495778657917533103390140494594107222473773536400695440647955404585493873763613063854735130,1112347978420169043338673450760978394979805834357399712179121717452712896603989836279199154021,812930679562905320652011979521542531252459654944401091852114345836,8478221253777267213504047140366522961165655066390285238401032241539198205147156038460247197728622,5051656110150742075622184093792212927203851650008312201108,5885399534165021851603330682901449009837418010566649462685,4660951425692861424941998940308442434043946997145539668636679527556875757096595105386963096139817211025014692,38182514079275920793124855319006760419688013989350698783823443215456304456844770918572153092705939388873436151719,20991059131031533011475601363614525901421065399341006150742652737033490706183151029667234044498466395165207410783205139267508,20991059131034238569269495840375070202125084468137335434289062152587238677633387247078293519573621531994924676815083637161913,4660951429247210679727076734528910195224598701115474685910470072701768708425274048518202799234629554447433668,2562385144524212986980041171192110674575892651935047892534534954489937414132605024519647352456057394981088508297808560076,4660951429520617020324953225075472973614301371784620864772121627254990034226518173416915863817954072400609255,4660951429520617020324953225075472973614301371784620864772121627254990034227329519328335646512847130646921194,90989227108187844665915259073110573217334944874480,2562385146628635624114014673835416827359187482519092699355984342947792337796555018614240062618111264399960802073847644150,139937897577957177456445226928950409149612561252133558034103245543968944870924080678510048934349683681036702626075168241301745447684123246591]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4022807302738918572691544677928351156045613085143435949589250621378849989943895853604965536182817911282523341753911131910343134638748164383666562698057951257261871806911067737051994331249993475126730224244431801524647117326205193344583705012176348577080640832622908785904222039566727663984823490778355516927121306811818947784642422827596729669491715483548204997942462844544321573242606719824966323312742373036751059070124781081053924160300489912431480365105841169636392449161098188626790279704383431037913000620008927892981036183907435365373546496423106030235502877522604859179051937622109887566797170978194106615192108957420307152260784915169335730850982370821520940564254698737512490144480950603891086701359459540220060701876324656336206996214203902424098582085440060213905953945266828870784751396428679963297791213585316116194884351994803773301280728070534070015947832540485599825994148742138199629787582937601943429818609760693698435763759851527691932661603810732582181244507908617932688102355338695683876665145858682729642548395621117557277267757132573369068684071373562316978205514524433487602918945839871810243121481729535925073990676231050106533615307411339756428101324620593138565014662888914626273570800882758034887868055631372239788442065073625841836625195528263265575062822677595260431001665599365427837799677768723599894964286644095968856809571764834553986585635200699028195926928909885148560578388991677414453216715584790471251232045037630284088625476217522346714990585598773849283393646917883317519104095897185911337163026049836799984441084213360066798271091590405327058140777500220359671897123909620474371982123220807182311478233912171097302341466928302260935484049267443771562720009519422558444679783938610583078704683246848118016637919152318670056375236797644635692912115530358546578859134283827565875687921935934330755029316258294630480237898356600223931344160021822062242324613999421314348814018529634411179464346544126597236655084822346284333301526926948465272216056546438309523718511895475679748471063592417683846046465026681882966886910841794871522843741442137725144221451136407378612164719062416469680298574304496651115208760729880345385499827177482892109747055359527236204932357387051241167680684030503648463935792980482964070930902700832675079253797035895567501071860980500299836695319617139479298042775664030052556359579946868967818149870842512661498474434165878768940524955146287752176640987181811186158255563023315150056896452424831823274680408489486162477184060029131039508214228833055844609562638143712919257129246271439176943592410090248000039322596545488410677753236480719534468120701707891651295591769128731211697344852358644116307791305675423385987180908564685596053087951485929834322709968095973794744377195461210680632027584424672720301224279254328121165497280091622286996522797604)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [21806570415000647079897671931143796855144720831311342877821832164243285879590070051990097783086664661369011567989630060327222616615141556,39668179987363388421982276262637517570289832664944515144794734973064674412590789382087222152262507224147864766255647034556640,39668179984900312077835750880049178597983138924584384256596214332210232295157476157045058466812213623889570813352239668773089,8478221253777267383959049196568118714427730778263716436346637014730265777883423785109612165972366,2562385144674556450818501290926436497675446896973584925201387548993077657354339682194976620371191278263794760462075281810,38182514079275920025455618457879484912270390762116490133148192199954644375227090332471519920232460917789056680339,38182514079275920859866298566367207686204333300743534013253804890779923768146442617314164963121543751219724534164,4660951425692861433089147592059887468817056897233846028849986339878357328872165079967708264443257180693578133,38182514079275920859866298566367207686204333300746825825837469432359371477492603488905431695954307802342839402903,312791155337428343684024717855680165365385898399758440378078416195096780158071056469500617808351051208908601815056792,4660951425692861331232375300034116810579881684828673111956566430658525922716090454246873052612136535928717721,38182514079275920859866298566367207681680873436726409842997157781386322475816288918084414891706990194709149893018,568963797548903444862489524356001970682173520648229927353852905877288103034007233103327727840779781128603,38182514110636175573416208499095265656897861173265399672056109597932270966337012804457251037270048202578024579484,568963797081648124156390086921372982033332138967688058909884531823223225645275667434075982294817393721757,38182514079275920859866298566367207681680873436726409842997157781386322475816288918084414891706990194707539280287,38182514079275920859964079774615364343532297875840210986798623116061873675100878362996498053401211919993061622176,4660951425692861429015075760837371976864259902640393012808348996376011634638397356091431847365103815579779489,568963797081648123659066865336593258961967780984151702027742158293770103433166138007564673375382179791266,24957425206976408823370266329414129303724984652604434071706490202222213262681714254325322296847015409657014320162304512082339,4660951425692861331232375300034116810579881686474981726835061073799893161809144511773383364711874947318923684,4660951425692861433101083956847402085245148175053430521461218682934207816628293738559995295005165850112147877,38182514079275920025455618457879484911366427686525729424335713451033755579163559152768252717756251479231846007206,38182514079275920025455618457879484912270390762116490133123672271300790153493356780037114973294561091834119045543,38182514079275920025455618457879484909556513670616891802908247238813521534916075066870569200557673803598708982184,69453588510943374105850516608015928582233447453382516533927861545410597934289099364350444821937242537,4660951425692861331232375300034116810579881684828673111953573275305272235533857028813124386388496225151336875,568963797081648111722884217856532549914512303607651178234774088721723418741338387086284294337641679274413,568963797081648111722823509453649943700878660921678878791592364642501447533420659538081704673926409470382,38182514079275920859866298566367207686204333300743533812386549358406139325401181074668839647846169528370620121519,291097155236826205443333400586880099246745969092086108746348834461461481305320660416836443120923374806858868136005819928491966896,38182514079275920826491501130224434105463255416388982120640844842620655816951172891772050639797955649603767484849,523346077309943452958940912446871601516420577277260610438836865718556256348026504513715690388685740179019323695808946,38182514079275920859866298566367207681680873436729701856546169551346420204202773531361876244614847550611936887219,4660951429520617020313514365679227706466493334547309999881362159168948467026883455585684545944719523852698037,20991059107636742175830215878199983079210461000566485685552893689709001965193874939429799742038159884657621115855326238851514,1886421649427258906689863823721013206091596155524546274812987324903548985846929697209785827771,30173958775669395187558697586395911565881229264253846444315060789506979916976225042876,612000591251862388160339249863546933496922759308369338921190626229101961258017304557996755999229652410608082598609378,16588309264942120836073460944160406407977705919963974027825632857825316874834976100774212516233711,4660951425692861331233370189444304862257529423716277081519381133840084454027903114273679921254120899855106544,171958756179495750593039165057711568278023577201468601389996516820695706620045106603321845107400342650570847309810050885075714547,9119519460973605978276347067480968618875044079574329618443240405848334017235463095837142571035756221385785846,45370090622333230064170177099419092048671164381494959473053609429568570306358477955773781981618046890077803780254971344306687]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 28756345464834780687787096405576952398086935852717593406294931287015168995082005900390978594703652122232621151279645799491177538840371056706584472100889251412140660628051366999963527845199201053480564441567590692679319481151936227610552782120298206723633709411900122255298055794570352244112584750451416230224021810650586283792987653640094872389351562250194968356135790894964952338429629084079331073169733784725360112658395061431482765109016157786838808804958521656932736713579277760472843740503512939821533279380435448463795440391845584827849745698402990259043822533258671032984777255954964020226495315796871179563502397953291486354652659959998509928184046015536941742808766651075882324928110255374794266583566250061476936222135653107179998224105160421376927563018239727330020502139611955879242348175294070717131686802376246583420071343798962106526144820122440185318564781265278654445610904399249403117781499544510247341958537316398570140520421988846652395449983983356567776356195660348387847793608629981503380636641468373306341328487094338378933033610439988638452368419620412647358553968358724217285244384931932840849564376075116346341281299724632370344874863132267033801206380683486627395140320421456125086823289301051725385931504680355324711179825984573904738714975861514189319627762143631007231263901322215358812739797447957202735981350986190462210741624452491157531067424750228913085680275639236710730357956872651246578549595890820854730898419930832463250584183992467717380178585962455888146370765330151584688426883619446065131488668517984222513075161393176933039155377983345763732241201349973698700550311469274335536364187165509351180537451140969389551341491852304045909686572997408704370919231246706979121750901683228031674018557644509913974666515642823564256192936036166728111373587256316948713213638740775461955395226024163397633826666369486071091748346361150672815418767013224234560456155249467954251108882345043195980638077310715013410231907405681181096122497670102334459978834331668017916188722914567473463164829404871955446218494563336956090915799215503323154522946734735236830021751217997480657624894939583725677386811741223142320318634140010768885461554631804352916789055952787250879798477620029667491806698879710240679584117512433539790643505717861347920821791023924667262431196086242543549474932422488964344423633848865122793068732159674713405319687468598117218890440618556462639489510696031947979222735315265144441511867733256492287177702625665729786983145561534685810847203576699912843518616110334395817253680972891767179540199901370820684837279352088608221937573166551990098590965797115150614294589060926308126140040050847290703259579707801040579106164591071296810921841104689458257945243565238614071686984690649299033423596876556354605127149355202973986118861883445269738226329140532948788812795430193073755920676708442104942819826745455676731694263745200370849652596885465249242725157671603650720997493248523022043858887808)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [568904646974549207287682675247597654519845882049248162530232124526078202869223166539535868880722571337421869595869730,38182514079275920859866298069043971271894231213937713010070433370094103303508931660830692407526001067555932979883,69453588510943373013025154173882556097869046303911129251695070459161794099599600005145349558003417773,69453588510943374591517739664448128907294336539910411784035857885896176821047705247178073535726863037,568963797081648111722823509453650495881046069418628573911065814937301335738354818476095836790145505411774,4660951425692861477916372759442505769793108702307093318322800223121194585861233028691993677379684359100023493,29857420399141067405472844320522955,312791155337428343684825741514146387938630894300969822453183857658147960370827264537856797258266149308786282208543440,8478221264719350075083031507089307348005390564167395273120530131779404580967490693273044406878929,523346077309943452958940912446871480069965705723637278309898390329264986232837365196620717082799840314154607901262547,38182514110632894630408309683765679832577557395460706824227827970504689430131462510608405602744623230776328176340,3149774629902527438719471227544310794493844670500442768601461493022623850916790998,14185323849531036181218321023245974356772099698850351190034981179403021990861757236910950084363156,69453588510943373013025154173882556097869046303935074494521099972573156494068335208143410483924419477,38483182627596004589929172087745329348551784022855182341505836492587274793760366537152076247319247021607821099926,573444107586085864750929243012887589207774812960875887416045450174872238900783400035121612514973009953687,573444107586085859280252092306983836953206517321813826854702919497365715702479609653582888474656347636632,573444107586085860275020115347424556571856316549237706654009946948373951743371935644082961313119948882841,4697654129345215391817396500932524309278144737153732964757129325155942685311754760985392209330826903367566234,4660951429520783902469729110789575698790362217945498208608634824692403377114975251588701812977571547221967771,4697654129345215359223825140178811592320667789900298869593726682968390271195430558212771696463417848866390940,4660951425692861331232375300034116810579881684828673111956567526918601961520114411258474412493017765235508126,10544838510015920413917114502059974368871101488852045677471,19535199401575966584884565914517955856997765584999190447970746734220137213784507983535500479433992190155183843946305101896500355505701793,568963797081648123659066865336593258894562974588727050404967604584749170015233123699210353867447437738915,38182514079275920859866298069043971275513065448202980612472922500154173536607840174174784842731952262941270721445,38182514079275920826491500632779751238995476986470262402021334788206986057270032977734219795069202935290727089062,69453588510943375198749991405911100455855306629181126222830327237653785603833931628797610895878505383,24957425206976408823370266329414129303724984556262701949167916011480913790492233797613386695015110224603828318058218669589416,36672904358092898409111822608221097,8478221253777267406191130330132828235753359899931794744174474070533254073459279914628933056840618,69453588567983864284600728646001076340076787537274904039837197028062388557754165201685312730866762668,3111107355559733768202835131394625585660204786795518996425918475237805053280723234651371969986023855000977047928778046033078553527213,76360514105272211220626409297536973593554163449636829223076894779959760120554290462975951481668819025132913804207,3046560694210987405196565714039810706021116278840551377164551420028498347490096626141140366686666589796505995840132858802,679766982863472013093642851542474683354897743170888035530625379215237635009778895031541270225702067201812192899679176,568963797081648111723127051468060213868195015696469917167037658343658107820983872598685006737420434129918,2662086505154274915256770358137183381604362904021499005832686573453192264710222443701327580564398610871292089270868732885400052417535]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4860630528064785081647426419924427479368080772245051190190433604205188018193291579518085251766724724004547199353371939829507198744333213533685808687921024086857169767153380378890659145998688844324636187182503577772777497660711141274874336213375127331032962878419260032439038360241351606946888882088333190675817233033588481102280839460924940396631404160775615340045929240170978943543472036323164955973305151451149307791734698733605526464773285734035136683399403406857002493307434661543695429041992403057541005252205128103019027482683301352505360451719942712418182177770241960408362835089373470301502163975312275580075379415207316084932652901179045325833401353469248854582663178696986615271067257803269575921652242851987616280395809811301689092281161468487882985103711626044507847432047545292231645527650975398801412983659837508806700406129289592243029942969202723835500046188782225619112633457235568633474992845537757249178753971197170189059400644573164515605635968499109047651241240639544837661942799478429753696325420735442183743706265619343009752647480889663563571146625638923469749960150567732251683816321596449073237878068000865002073123693124591602407564671758798184560783205949924593061773571578800860719832812899261510436774872607347949602954632776181351152064932400714260978288542435764031790012896576328417670668758148099555136177144269141941783147145469789203928419148824250499343787547529690474692420457394498297386887688580512459323260876380412682450001950556362995314153354708775821827911890010409240890293152345350149122322924377703665212294666973212184909881166721864341141237766400678725904786470377621837587895813265040977590307650550077484518808343621574018178384282632173144378938205579018048816008656132875226898094403549556443196944091493517580716215489930955631657887330139809726762323079113872702674717696208347300779706841565833241273094569592766154619244521114262017735452440180263321560611881134724925609471228362560318605404340809086313646932636004757720199965093838350110302330527128214490648733631403766877491349479911366617247491244633007235707052066993435897542131796050909486768065821413621422217629766533832465831386943003167696159284781083053094931688691369540494420346696336845736578102669777491931424078113153679554435873166171887681487544313158180009623109796173111494780167384995147915376668976507113864101544153590476831646582434311691572462805199685830435021649208579819755382278845933332408794464976635002468947134882184103128425649089759558787996557360095577083129030581027999534494666015890355491585276611237903317196492103323407961616688634424244024509634002979212847845875848890807516251348025688317592848085640505052759583861181948097217333406654766806144042940994481703788872569035133749471296700093237413485115552874069416473755437536302269890274573245269886024709468287488137299816608014870568023611350787085009967045698627282008293246490733292254761652111689791496792403946617226352660464579496629908847277205515557557501462623268092219170407974050301258199211605)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [8478221253777267213510379962147179452601000900513974953482017541409124999796608862072991318656283,568963797081648111722702062992445899553744873629911579309783392002804240435277391911415402939258257917212,568963797081648111722823509453649943700872078099882480141921830637814776031101604437510427788738608350507,65538393181146735252481528070125906992545347199615424397232041265048337327318866859012229601167673070039999825196,1723345525675856762933772141869,8478221253777267213504047140366522963174425713410029948421115466619039601613541940469569624851774,9321347339181199526631240004399421410666692341027029506703662232842893691040987094064230644766922691225699665,8478221260739914251305006807386896289914716780166263647502356140803136003358111102161961837774297,4660951425692861453459507355404745617624422286664806637013974136998168993959482946310432043021291525366728160,568963797548903444863946600137537569302692083659128179144739903972220966213671285373699693880442802521569,4476672895275012006217856959970,34401264526974030852446775298770403,34400779250851853524535127854826980,568963797548903444862489539181008889698786603612620736819896991665180718673847365000520099534546783028711,4660951425692861433089147713506344149842903497093282478884602330065794802727472425215141245717098162823480808,7798464258163324787600947434114016971690354295310721676163951184012899216341290470750040464923403712364398057,379282492154376138338211245102833973927128782091463776444556057109471917542198482651137818248345908855009270833464810,536890516939992131396158883461111011041305031309172014924743523100963153396794692487298149004668148194947489218020843,46299132343063493449488677380717037832901462657649386773139696461678867325044257586507526048175495568269586318828,65538393181146735252375600707326021973261240592141516350967751195502005091164130501271326076154946402264805393901,72302195819535374948782871775519820688519439186190578500984528140898132251384155666618248418077415755778950809070,536890516939989891651416807510688624014424273465774491509468927822995724395955766844576312082124624695630774430451183,2562385144975188253885524399194333871973933227608213584662218467810404429659766909876983921736922539652517693504939476464,3046560694210987405196565714039810706021116278840661859029286622495228734190946508497727786894385195556491230291402278385,371894615992552173485908900639625330324843295756903244282782155765197552183849685808163524216304197356487608006460914,18724296300861998527270742314999097192343881056891363428164082946718709768210786706442220508857843,46278316022432174433921133591217486022519981123595298617846166516463587431553766562382795971571513575955698535995567390180852,312791155355780816750305333365043517782647326290720804544684433413330690471510342880068656659929929729213981700244981,2384667895700191233506416737612055158324922556762596490230804044704606593479554197208923398357517549013607365756240212769649690002934,82979367631130277763256482645048452721321042048950813261599866771511078217636351936362853978373034644484349806071,162270744364844851616870378507197114090301146324901049055498953647855118405934068834574772416725716705071971491445006249470527262133164557816,28109873077679558049706769310395922730131478296274205908501667924229039179777077724665,4660951425692861331233370189444304862257529415487749860543993047366656948507274946018553884916373294311130618,4337685633254441700026439444810903905888085505485139692899908236602949845579164012305686954679799430802277012949967160827,69453588510943374591517739664448128907294336539910411784035857885896176821047705247178073535726863868,568963797081648111722702062996064733909343067480588413721220111375673806183741266271604108121536551044605,32291319492581300602383184215655934,568963797081648131617452875236370303555895666904040304503742833601060246102624094129383805917406097950207]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 134329704244598517883417896125563881815615636530020907325100909026078748598699103109116004354961050994274872665841755098685269681162046890358268451191746909172730152844666976188376020680134524155674132867495178785537722744009451704578638898425436893717567921979161763793036691484439398468548363605149521483298495817439496674261744761581078204431372592412958744627226843518454425521647134355182364802861071760747431058158696225522461783925393874436551863888707139718663940957387722069846703529576444763106948221892499206260498378384230243372748374773832611634887744621301267593045937776637427075751354806277481379421009990383040142854227304095478996010906654513680489121574316123383251782980397981311851967368642670212278864973916519186453341094658027304334279256348698713709510265810029961667044569243150936217348650289801416006999209549995854841501637164667506761671024210478894598020068573628986678613661009865135396805416742214364749837128718244875531321182197404600818376380323328106614023717454946201539217845252827017966997792670489592521525056655075658027015288671632922018718607209203098299833157940309687513080003528588339206225230402328408769039431890591124350934676025636465935254692960453311689323856831449182240987438376289415852375998629646515840137382027423226253283575899593051077657063737717430728296160189480075648022124965374693467476873172357108400070916684251112374663348898689216310109914493317458772508696006861573783843859666273895001947074874705374411446465980375674778376485934409484014510754508443309346609819244849048916992297244609132758969775210298435278986773418289886269491946214288187941793035508978503729342535067526615816953660412194560146574467016425354142463126894337463545895535745143771416945179457684797875485812793363808421715184707298888005485526716481097713883866439093984479023235758314274773704344067763685744310977858480198388176175922497097823347374865305754417840531761807970181755461863984063289506792539678792622887495909813274378683726780927346841363213728730859390255895610102920781003339666451392541172883878669530179761842236696963194859229615228972183217883765332999875756910355066289000011413793640519543065570263000944273222844903870206223692412273660458375273716567232660906272955126362296850901063891936736145415252653139420151553272506896872437068738949114946390266406871562129948943416715222278071750481553194498655686655619967163365778232319736824460367060584193287714753055486031951508058936915490567452762681359825451943268478177483048033420771425989086492182688798431432157821578982665276763499713063593504164780088959303132537924932920608928153061544786019514068481082652070645717543464296435837910503499512981310981464520442305366345095723598628558090053743997326678711302515252830487331704925831460146485853653213267310013538246897487079365502169993219902115940871507349521815568360097249467688772916914278842912729122375003083856262106617455812188309103731412456)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [72151889094243864628509955379780536324688747093058680891269401171518262020621861424371110075008875876049102161417,2057532671439533628966117801961611876570279351899439317319254798928549601836856328077437617706,568963797081648111722702062992445899553743227321836172171695698610469821290867878665706417359821140510260,8825951638126876824802595195231587621797420260048385420703945428120299901390903290203077548958121208238425654,1780495778657917533103390140494594107222473773536400766219380274959785894255681958871642719804,72151889094237849622246837861164526024448574764282801577139550430977234410029368861578047764102998112167564265032,6770976878199772750386865984994753095131188837488245964500875580390615375866937449758883628135531531632494164,324943386133169423836224891837428124652336313059269672922118086061752615981868365290192611503076777035000353192156385959072614013,2308629782568823608051042810886903964124806,203953309671887385328775936792075382610082376443700158788602888940101794266016310149448841682383211686464544295620488486265333798224898672304,1034939117892732814148443254439272822407916878222050310616818320303926823532902621683738855383,95279745227661938168672328188449398861535021241070110977812910412923478922474933703754622540945999086249054987070668685061780310436247357416,4660951431707867745096526107896865847485934094942484821733703694837759228138318592719086954831439333752424443,454392566466302393917135222771923223354166711484713121184854718830659396791470652737663136546008762561424585205598207]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3210046002353536737714673507281109081373978067251828717271908182030219315168927650393630044338063514570570807200592071515234938231593713638553630014763197473311423414390976450839500549513784098054844142489234155159710464320419085667561446591180035786516503528018292763817670224618767796574002300204897246344269245609750529629396516749193777662459901845537714532025404078244110644904119473902708805393305953315184931307214647152815165131634808723446929705758311191824589665467077966755530000287760510332274796299023036778259957781842287144590372089020962232560819234117075224986437609993613984034584229931218001827595978807741412219318485760707846866278080869245146093061959853419928449100930592093264019061467520600105570072922610840437240209097481117368192843461076917589279148744672554249305315267551769432792934268877326957563845826873145694072658120323394891821132236154767478958235523579873586421714978677549764216154701311643640260106829728520581500781123000106441145282721653745322935798611420538560996363297842593781738554079313485783630944828203097438901642172096547587435012426331039813561573663105621512470656413236234427567789140981490996858465421399429781005594612491614591674184053743190803658193044178047474074952325873534653759970517388886361825668122334373315887457427717680984734890428714005512550979981158930144917444914300699246991956167906312567654367842578823251128151562567309102659452293299697423906996394036940755132689400448592483535686249035091483023703596102987767965902390005808106380835777589001477505369593305802790946290770760861835592760148605212935262857685836510044154089442885950512070336036716814162583052876202956785380347564439237166494345928032762116790171680380664813053084134085717925067760321667347255103635843401591578121880753284468564549541448708960347013436794414180430534995350280571945935723137528688778381438104326054610471555279093361892358878436116787728812283784932144368009855082290492972571360693345698881684388803021460293713328623200408049255493909512395702514111870618520233385558497516946387175261651571517915491679227411773111685994286386826016139161147166762142200328654697828244564612207329827144885989551457744457081653880803880790253212906865030292125651382014635080045011227663546168295767876912296032774315226128252243093918207687551963024781246195641082006441079479831736371711829220789034990450468499823082954794259364912770943988372479480203569968144019038792827433991506186171724184610686220821353453809230505573434694289786650441648789756539076457450978891747808346656030994641883947747182494459589945425218996740223745288997314694199170056172525689634875321225141843375165645009245484279461103206259612173463128269028008339262411525430825815382883754466818085728194655939349607597898503785761588813178644289012473501483957688542877340476457240347552836869023110415681994210639664652498773665538354037781484711765801880924124182496804804313155130)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [126335341539640236102104889457919045704091415798519331789032105220706933207994703064189244]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 317 s28 18432 (Replay.Compact.unpack 317 18432 7796820711593693329555665939993067067974054421043199584349362244704108123884940122061450359105628939049566381475820896378584127923543177462692127072104174639804031578985531309501059191295068499272730249175393383879907820200215958166740621621602910291399418034915690862384886247095356463983652906325756972405618313550815828086329858584626245132089171016665963364382989737946781711570522679106743964250333309825746125415476197747431154635440015580458871791553626851514127261525499260049321938171108062158571075194890974770361911052748648964522163992730625600261173485499458344952984233232855207853092632334216455296329394829100103599101508870440201852505446293647742264678348285698131851576070055136230934887002370265247725450643333875453196268865930307259384482879810683064526708609190002558644489978928239431195715266481311672144969875896467351451225996182858589517397270615078610399577428536151679074329275002837459327084428153178092839916375283461474613218901057443585629959743732866943598940756761030880656316865431494380830972942681198202856853228707513095584495494007298174917732733868378341504232076810700949519733597199176501526474102368704873528417101459560249142256198144899288580474609741319184164399943007050364699163777772040207852600033802969043366846846841684842752103134520446039977205862699780781729402946545885445058233813940650525067122740140499977352611091843367085351847108638076507906376673727201953029331256565315861964231797079140591790237821310201605781185873431438790913460747226443626469872714147472732701934702742279599632102843568733990522044169158609069212489348768882731084728288432418699184121991268702830930422531415596026272733430183868844438435106480462555846019336267344749003348974454572743991549792)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398010165652184312814805243819019243975224672871480819720 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))) 18748
  rw [show get s29 18748 = 32566525367594646634398010165652184312814805243819019243975224672871480819720 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398010165652184312814805243819019243975224672871480819720)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398010165652184312814805243819019243975224672871480819720 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398010165652184312814805243819019243975224672871480819720 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
    exact eq.mpr (j10.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
