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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (leaf 4342021)) (.fork (leaf 4374789) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 48933166587913) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 4342031) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)))) (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 47830836387863)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4325655) (leaf 31337759301641)))) (.fork (.fork (leaf 18143619751945) (leaf 31337759285257)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 4227353)))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231748619) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 34636831121435) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342700049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 4276519) (leaf 4358439)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4358447))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4358451) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 70927023349823) (.fork (leaf 35738356260921) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 47834057990151)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57730333745221) (leaf 57729259970569)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 69826438225999) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4391247)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (leaf 50033618231379)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4391251)) (.fork (leaf 46734814781461) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4391253) (leaf 47834326425623)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 67626072629275)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)) (.fork (leaf 4391261) (.fork (leaf 69825364451407) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264549) (leaf 881482221023039860632889884708)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358501) (leaf 4391269)) (.fork (leaf 57731273482311) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 4276585) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 69826438324303) (.fork (leaf 69826438324271) (leaf 69826438291535))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 65428794531939) (leaf 64329148555347)))) (.fork (.fork (leaf 65428660183123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 921101138278652443468940214324) (leaf 4243829)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325749) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4235779) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 92918464454791)))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198828687)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4489615)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 79724190736521)) (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4571541) (leaf 87421711769627)) (.fork (leaf 120407060602907) (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4424093) (leaf 4522397)))) (.fork (.fork (leaf 122606352326811) (leaf 1025081454921766890906921844766)) (.fork (leaf 4407711) (.fork (leaf 123705863954577) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 101717107876007) (.fork (leaf 105015642808487) (leaf 92919941079177)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133602945163315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)) (.fork (leaf 4571571) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 1084509830362490931464203714710)) (.fork (leaf 136905775063223) (leaf 101717107974313))) (.fork (.fork (leaf 136901614297269) (leaf 136901614297257)) (.fork (leaf 136901614280873) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021037)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 105015911309487)))) (.fork (.fork (leaf 105015642808479) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 4473285) (leaf 4506053)))) (.fork (.fork (leaf 4587973) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4407751) (leaf 4587975))))) (.fork (.fork (.fork (leaf 123709622460617) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4587979)))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4489679)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556881) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 141303419248849) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 119311441764563) (.fork (leaf 4407763) (leaf 121510330277973)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631383) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))) (.fork (.fork (leaf 4407767) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 123709622509769)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184)))) (.fork (.fork (leaf 141303956119769) (leaf 4473305)) (.fork (leaf 121510733439131) (.fork (leaf 121510733373595) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245066907) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4522461) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 141302345490641)) (.fork (leaf 123709890961617) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 134705812644067) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473317) (.fork (leaf 131407277777123) (leaf 128108608643239)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 141303956250857)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4588015)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344083))))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 136905775554777) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 141303956185305) (leaf 141303956054201))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1138699) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1335331) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 4 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 16 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 137998441078801)) (.fork (leaf 100617461096501) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11677319179)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 16 1 (by decide)),⟨(jointC h 4 1 16 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 32 1 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 32 1 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307)))) (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3842059) (.fork (leaf 3940491) (leaf 4071435)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 41 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 4169867) (.fork (leaf 17516593168) (leaf 18858770448)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 22885302288)) (.fork (leaf 23019520016) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 28522446864) (leaf 28790882320)) (.fork (leaf 28925100048) (.fork (leaf 32280543248) (leaf 33354285072)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 7 0 1 0 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩,⟨(endpointC h 7 0 42 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 21 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2302099) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (leaf 2728083)) (.fork (leaf 2793619) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩,⟨(endpointC h 8 1 41 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2482211) (leaf 2482339)))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))) (.fork (.fork (.fork (leaf 2727971) (leaf 2744355)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3842083)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19127451694))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 22885548078) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 29327999022)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 41 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 41 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (leaf 18859065396) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22348726324) (leaf 22482944052))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 28522741812)))) (.fork (.fork (leaf 28925394996) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 2236483) (leaf 2236611)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2302019) (leaf 2482243)) (.fork (leaf 2482371) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 2793539))))) (.fork (.fork (.fork (leaf 2809923) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 1 22 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3579971) (leaf 3580099)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4169923) (.fork (leaf 18322407502) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 28925608014)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 25 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328261198) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 18322456660)))) (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 24764907604) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 29328310356)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 22080569430)))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 17517379696)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 55 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 22483435632) (.fork (leaf 22886088816) (leaf 23020306544))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25704661104)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 31610241136) (leaf 32281329776)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 38 0 (by decide)),⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 62 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 17517445240) (leaf 18322751608)))) (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 22349283448) (leaf 22483501176))))) (.fork (.fork (.fork (leaf 22886154360) (leaf 23020372088)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 61 1 (by decide)),⟨(endpointC h 59 0 1 0 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),⟨(endpointC h 59 0 37 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 41 0 (by decide)),(endpointC h 59 0 42 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 21544009852)))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (leaf 4342021)) (.fork (leaf 4374789) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 48933166587913) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 4342031) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)))) (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 47830836387863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4325655) (leaf 31337759301641)))) (.fork (.fork (leaf 18143619751945) (leaf 31337759285257)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 4227353)))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231748619) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 34636831121435) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342700049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078338053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 4276519) (leaf 4358439)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4358447))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4358451) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 4276533)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 70927023349823) (.fork (leaf 35738356260921) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 47834057990151)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57730333745221) (leaf 57729259970569)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 69826438225999) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4391247)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (leaf 50033618231379)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4391251)) (.fork (leaf 46734814781461) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4391253) (leaf 47834326425623)))))) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 67626072629275)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)) (.fork (leaf 4391261) (.fork (leaf 69825364451407) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264549) (leaf 881482221023039860632889884708)))))) (.fork (.fork (.fork (.fork (leaf 4358501) (leaf 4391269)) (.fork (leaf 57731273482311) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 4276585) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 69826438324303) (.fork (leaf 69826438324271) (leaf 69826438291535))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 65428794531939) (leaf 64329148555347)))) (.fork (.fork (leaf 65428660183123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 921101138278652443468940214324) (leaf 4243829)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325749) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69826975227967) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4235779) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808577) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 92918464454791)))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198828687)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4489615)))))) (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 79724190736521)) (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4571541) (leaf 87421711769627)) (.fork (leaf 120407060602907) (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397525)))))) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4424093) (leaf 4522397)))) (.fork (.fork (leaf 122606352326811) (leaf 1025081454921766890906921844766)) (.fork (leaf 4407711) (.fork (leaf 123705863954577) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 96218610196615)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 101717107876007) (.fork (leaf 105015642808487) (leaf 92919941079177)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))))) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133602945163315)))))) (.fork (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)) (.fork (leaf 4571571) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 1084509830362490931464203714710)) (.fork (leaf 136905775063223) (leaf 101717107974313))) (.fork (.fork (leaf 136901614297269) (leaf 136901614297257)) (.fork (leaf 136901614280873) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021037)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 105015911309487)))) (.fork (.fork (leaf 105015642808479) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 4473285) (leaf 4506053)))) (.fork (.fork (leaf 4587973) (leaf 1124119076801860423673539772486)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4407751) (leaf 4587975))))) (.fork (.fork (.fork (leaf 123709622460617) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4587979)))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4489679)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556881) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 141303419248849) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 119311441764563) (.fork (leaf 4407763) (leaf 121510330277973)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631383) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))) (.fork (.fork (leaf 4407767) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 123709622509769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136904298930377) (leaf 1168690358493065901385463300184)))) (.fork (.fork (leaf 141303956119769) (leaf 4473305)) (.fork (leaf 121510733439131) (.fork (leaf 121510733373595) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245066907) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4522461) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 141302345490641)) (.fork (leaf 123709890961617) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 134705812644067) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473317) (.fork (leaf 131407277777123) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 141303956250857)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4588015)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344083))))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 136905775554777) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 141303956185305) (leaf 141303956054201))))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1138699) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1335331) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 137998441078801)) (.fork (leaf 100617461096501) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307)))) (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3842059) (.fork (leaf 3940491) (leaf 4071435)))))) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 4169867) (.fork (leaf 17516593168) (leaf 18858770448)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 22885302288)) (.fork (leaf 23019520016) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 28522446864) (leaf 28790882320)) (.fork (leaf 28925100048) (.fork (leaf 32280543248) (leaf 33354285072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2302099) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (leaf 2728083)) (.fork (leaf 2793619) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))))) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2482211) (leaf 2482339)))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))) (.fork (.fork (.fork (leaf 2727971) (leaf 2744355)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3842083)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19127451694))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 22885548078) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 29327999022)))))) (.fork (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (leaf 18859065396) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22348726324) (leaf 22482944052))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 28522741812)))) (.fork (.fork (leaf 28925394996) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 2236483) (leaf 2236611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2302019) (leaf 2482243)) (.fork (leaf 2482371) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 2793539))))) (.fork (.fork (.fork (leaf 2809923) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947)))))) (.fork (.fork (.fork (.fork (leaf 3579971) (leaf 3580099)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4169923) (.fork (leaf 18322407502) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 28925608014)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29328261198) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 18322456660)))) (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 24764907604) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 28523003988) (leaf 29328310356)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 22080569430)))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 17517379696)))))) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 22483435632) (.fork (leaf 22886088816) (leaf 23020306544))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25704661104)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 31610241136) (leaf 32281329776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 17517445240) (leaf 18322751608)))) (.fork (.fork (leaf 20336017528) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 22349283448) (leaf 22483501176))))) (.fork (.fork (.fork (leaf 22886154360) (leaf 23020372088)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 21544009852)))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,37192959747954937597957,29856974738307892275596510602104839,1862084285640941804983915515915,19959713518988996835090832587165714,244597423605448176702958263867608043544,337644682622688423273183280481670402075,1644360053834124907879560590187592116539421,26611551472501694385986224773140512,20771693305280312827445610525757474,2535586541190792238241093783587,186104251986539797038821883895200616484,43974660955555465882030788471492645,4476666847251496850742612987942,26611551468874179003327384360587306,180786690887054981592196098807461842987,22717804197570936019325552790081581,2795589178279578608743152335584827031729545696354209435697,43567507215594198805125342282715187,5002604276566349812019849568969274570713955427343873642553,42512821916204311943080085215842362,225985959915699185630443369616426799163,16227383606804815303860664960028732,24502874215652749248897149037776957,2341300876828104719811335405163223560130622,32886730854116157514563312765433374896712696565826,4496476306026850073976747790403,329669314529127012267222960764056244292,40161567950068951842328705229721671,334986226631124635566015799560618381384,225985959915699185630443349819848953929,1644360053834124851059899494347431228936266,204715716399240931661029344854877540438,43567269502090665129625028923592792,1377628525435628610650907862255917913444441,4753999269073820604872522731610,3169205089899514502266808701021,140940972127,145237708896,110339657826,281815159004971260743622292214492958820,3644650234838908665822849798245,252573765135816230549585931148931764326,337644682622678749505226878858565652584,147387617385,42269670743487100654289191162679403,2308629782568823610469485178274284269998188,41216391921713714539157274601623661,129667010671,146314006640,212692057483959033993285391561339703409,310729357443093595971653747,140938743924,3347527697054309484932488564853,129667797111,146311647352,146312695929,334985983202574757716887362800646361210,281811264772426257750606996552715341948,142013272189,3644632100508856551023087980670,142011240575,3288099320137791868688260272256,3288099321908733349556975440001,3268289863133344097525284802690,47375869029320258097283,19797454230070967997410731858989189,212692057929625910616795628322530791564,6154882267793533346930356730734165266135311712500276596879,162180745131974368052331511499049046164,27009078124535231221932,163509973147561488850522944444506804403,50423762754458801641085045323820350846938426102480231706955990,165503733912548318768011936215374139612,157527554463181638037748250011839008992,622640626329036885969886899039007627939651002632245481,220668398984603230484223859161219600702,289791906223162394432705172794662064467,1355834505569181690255847324932021686636893,1355834505569181690252895809805251651047794,1860309398156054133767157867113923244090063695028342997501971531846177146962481553,25962752021863400093072131648688531,15253996386682796349179506987930008,25962752021863400093065534578921901,25962752094399687139706233443357102,1860294019519202302709953174092476777727301932608504592114560041385801095999951318,1860287686255440269042132836363903661628364415668606681457138269534719771333661165,1860287686255440269042132836363903661628364415003667709444250565249839906071286268,75532169540351214655983836743034664449285604635107842848100863]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 168058060226364787905264159389287179253896632169724086744131370930082556017232341764449395851172793281182780244102813749861721024271017966580868494731292805696187179350960958264060613772129371099505087413495532077667520994876183905401854214845005093427431356941199700314310781468218580138444129180337703131536076355587123612065782774110864454605118760369864307085281213489852637394508163875525948447498175458183814402403615041964585649551440694499426377044134230259431074296892086854064000804250429954270910624168306290372465191086066978700179771352758643247163931090394792441868456119367675514273388542122682893666896188005017064668427119966425264228075123759493051449454435170448660989451323771019792562963551024103585136620601161846560655539057436471910883038465329640345033999503026354288851825751800953294597566457068628644867061561247402775799631239295655009946282646900770750729720402462027259550393898959250025998933857704694763106889362152136709664175941326371735323734298552724660327572187786712903468612290128124518383429192437772061182392876181724671529208373275620433368152591466688195764370389620693806886731103111121997644733235354013798795777084630677087541101340824870154805101116227566828534234147568302531180808605094660707119375548016115977402820662308016173424831403482658130650807503736534618346204234856757844588880678336173690958523234988323903455547490410213262888272944336780995484269873403253864191014963858442139051036360492349550700392312762797446723176846394127654704763740997528027532459456675018572126572939279054398291960941143037890899292185376345000846832319865664392156038178260504968513280168879213614656119080954473830951138417222822331100952221676718767637993980029991265252969321889933466287137319702374198430320766681388960797193719442474864281109476070989837388752941163201200471326313022354873083835509996359108910302520222710300150743218517096851074579541480042992085297619808869801390994170464300009502759700151459652790962254960900463829313487797607250400393748612683880490624806846491266602891888414351386688521182199949024738911783771561931170000104940226854245058195473811818900995617594001383852060834756723786721549289251743123681837664645180962020674501605158535748171812019947728163676263807939573100144629052015899030202961878115173554988846875808512005577732631322265419628840964140137586481088282170720535035354460106992010776679769809567064125226647581279528047969489479294842962255859732826496827109762965537294729288207152120627477864671999612805923117024891611929667673710689543947985231674845839942532175752104472734285120779087399427672672869837028209294706365681518171295732824858241439342387000419189987879964231499748871711901983642161833588574687989945760465865060301217327072519542247985523383050121446784412841607867167848416952482310748580466538830187906584572602472050365901539617343168101211795214769373796633457400932385065616855485685063537390846369791961037408612146360772282856258306420835744003925546468065397730012221309587613594374279641055812936557719916593744867015584133182408848142597959255545191487142884412302774388470111866000789728481013358524599643990620753443678291086325886242594131551455310)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [204715715834702797636837746145349112494,25962722379003041012121119165551319,34401264525765547754731697400451944,265862476172014914599720371987679810411,2341300876828104719811334990829858818790252,43162096766047774152942870219264877,24989711368122979023220606944547695,186104251986539797038821883895201076080,2308641084901010426155525582032168899842929,751328401830199965595201289394025873053751355124290418,220668398865760987745790957904384791412,43242750948432238402841872903017334,180786690857339584946068513693184037751,40242836255903469238386607994999673,29858083935000943687662457752916859,285803329997958015855437189731939980157,30830530399284353119650688324735870,41216362200273177273388948142855041,281816538773338266188432059822844941186,14485697026457474855101335180237942335559115874175348759058346285583161243009345728350422207075203,1670495835935803403256756731377368470128341349563869662595850389614740925964328629979646301060,1572718109071748049404523187705968969289670020342185793701763990186317654539550393255330616198,15553690544417929896327797479316139307753964840143166602876563422113948080208219403956920173499271,15553690544417929896327797258460256210455923642230979010011748943678460970755849638756145011921800,204715715329584574506237204186199102347,4575694797429831507103958143890,265862476172013705378752852179152278419,22717804197572706780649241734026133,25962752089563983969351706162402202,4660951429794257004886187111263279378408947112056880145527672809156072084281222552541235006981682782983197597,4912455596463784758257670165407,568963797014870003817849853623510576017817960606880751850709165201762810058040256408420510956167321392033,180786691213871151963536491380830639010,2341300881777161219535163002771723456517027,34887794776707811614253449079100325,25962752089563983807211123655054247,4536095224758220198756466627496,281815158995077412869076037362729096105,122047429718497046194311240301905140033911867413422,3961659608259324773984574608305,42594189297145527381072347183256499,281815565128544398711162796566763541429,200934009304173530858575412779088788979938898820462668255761674189903476305714990692471734,4575714140242945341170752361399,4912455596463820795857493038008,329669314529129430118844100839923422138,29856974723800339286011030179058619,244588337076025290608459886472533021628,212692057454238801643915383324452230078,2177964678688214697677821434996383518561215,44542568424457712653901311507502017,1644360053834124851059899494347431228150722,212692057454248473050364196373801210820,41945152189828673927506035142104007,27099339509208760423651869536490441,372204367044940739490769006057225262028,220668399459952862018772237913366631374,334986226591504507170974256626002564047,220668399459952862018772224714126824401,312791456391268754681830207451501694117983441305238283127104751359139171723269180494846942907047339264907077489562578,30830976061325863755319076650914773,34400779250852148744550678072136663,200727545010068633427437175704557556697,2236791837356790513528036482127426249792448716677281011409145776675845958262398159471118160859,69453588502782796694643507422510053968706639639961167720290534699993413341466711161348743534335529950,2911758290802529200292499756000,2373977959347879584934389398718513078211555,26611551472501694331934218119287780,3941850149484205748954369037285,29856974723799453788243500499112934,1644360053834689409746400777396955475514343,2674044785497858175912212894696,904031575804392245143645056591249485087655456158094314,24502874109260193320881697697502188,5031294213457524220588436394989,220668398984582678007402633110841857008,220668398984575424452448907742681633777,2191977045877431841341478827610169279357517258342349342758702344649462538703742826762596029426,26936099741556029352577140663915509,63734712477577798365112436900122387202390605885861452392198617285192833668973167187349853004381214126893379130361,265862475865002157194043504385235358717,38944454997077333451023074685096958,380176407275923842260080016913644009504578146004177919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 54529890200891992906574814253656429050603726674353540617116558186377428796387421629763378051962087475884575799165751652785972558468682393442830399523368430720708501906154750487681182219686673729437212415139784169139414935355662093323548662602030834772708829890229205298140216010930247497729527661543692318944253510255117962863971405350624584977752378019778844321094268083191325996591907953445521347922370641500408474728869607309380915363790373105112804540749609867833894238765055941177837776882171061987169508320658907716341234252528531880832800829770612505747905670008874977006556956052597663678097504755129370669736450017169779502648221808189417615145591465433069691338464952059543190249911831533382525256068489883969984116361614638794377457668565961270820203667035828615549730822611033910918848014704510027830589648418068764352780453102919927170828495565243883364913702920553605280603903787421417678379635733032383598189411940506939121580753456369762218212555647208998055347066258211019537320988765683165980387382952567836989320383765289828745377665929022621851763122815854878096367214112579432128228074445192041737400739285119884355702161671749545798976429666201850518195972282530279212349237445028628189305865221960275730934037379823812549605060111332306001389883473877834089876009132440513732595384745974316453920972856782336871615580420176370997849314592946475834103597541345276601809784992281965085928461049255625284692184712789495443494784622521456168837236792148281693257863922678160691893113935647364519399006430736637163099982092884682231105887769814418109622397328382292836218219186944643204242221756316846143626461033098488821326566396969806202981751787014012898144951188635633301381379524305424812668972631934573818448724476047163708027379074079491363226529526934246373568314793185201393931281801428284849715323814689030033656558931733738964316319839321130222876361191723256522014358840288520195623164662415498251123648923847872033470732763325725345790252673215257819828006248341928747752999477423987777737859955862263157164200532916081115451286027817569872853905517494401857245932634008753897309696450023898020157771386685945202410384149382854546242902477590975503120960109755539812654566429767315200917085010754424715974023436038747945434930289281349076640260417962420948843275258760514463972258055689822300226193660543577142378638324643845966411780318909376634351104132811141903498877500438754295836075713828672573769088724328108794128063431241411516769566237648117433438963622380962348189641288527494188291553661609755952119367526573751843051631526426291903961776729350784202403996539842226241831321521483491408032079774292070440280240640513357548704257320341838806757083197956167574537453844135421790626686470221756386659493193793846212851561361446520028549158128167994175731556993784253251765566809207446199799477977686256938587689831116254708992245155641608354104018710787276562990458471593046507500772362696308442930384576336954998471174843425147858406209200290847266781464061257870185523750297873521588295787077892939732855850570708734990955491716619078301008520280350348455378386786566399679317354392678302668381424227554903042475662714515464942106611414461373236832)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011848043778158188776342066183,10544838503802665154547823053070619421558557720623975765006,42837340469862738669863241236419607,43486615319706200879726026239841306,2249014053214797451756995306885631867866958373364995557776514277231385215097116254535731155999,45434994447018386152554990564086819,138791064612,138792375333,138790016038,138790802471,138791851048,138791982121,138792113194,138792244267,41944676733798531495709248820712492,41944914447302065171209562179834925,139867362350,139865789488,139866051633,139867100210,42269195287456958222492404841288755,145238496308,145239020597,145238627383,145238758456,145238889529,145239282746,2204199261735438736147741351112876199215625222378626031398967529486175857466184772172183802939,2204199261735438757859089501740625548323826068704344960262519187345588826502322846999696413756,146310599743,44218049870799285927118155486925889,140937827395,140938286148,140939400261,140940448838,42593713841115384949275560861865031,142011307080,142013142089,142014452810,42918232394773811676058716882441291,143085311053,143086883918,143085048911,143085179986,143087014995,43242988661935772078342186262139988,144159052885,144159970390,144158790743,144160363609,147385390170,147386438747,147384996956,147386569821,147385914462,147384341600,148457952354,148461098083,148458738788,148459656293,2253088125167466402218184047634701275080860463826608501414234900270681008660504853120585340006,44867086978116139380684467528078439,149531694184,149534315625,150605436011,150606222444,150605370477,150605567086,2285680700788818179598479178649251325657683958125263481424413147460351109456718240419519698032,2285680700788818201309827329277000674765884804450982410287964805319764078492856315247032308849,42269848960903835281478738002482290,42594367514562262008261894023058547,43243404621879115461828206064211060,43567923175537542188611362084787317,95715125482267576583578257244383515766,164834981778104946304777385899448243319,159518069715737120298897820064782914680,115655492768076770837170861059892188281,43163225779453746131677400647472250,43487744333112172858460556668048507,44217594224227918884573400583509116,44542112777886345611356556604085373,45191149885203199064922868645237886,43812183745658419133560577319638143,44785739406633699313910045381366912,43893333193531506056603218662593665,44217990394058842542234905365320835,156864157617870763629943417648714355844,44542588233916488025066368329192581,25963197756440607443559670334100614,40242836246231619887554211526120583,26936753373896771997326899487872137,15553690544417929911155517723325012139582560275516973770892109039442357137652964153576116181570698,36672854840490146402280107889759372,37159692081219339868212979138925709,26936753373896771997313700248065166,32291636424574613711617968346076303,3169281252668908119266956416144,3169281252668872081673844429969,3723878398533908730527935632530,3723878398533872701730916668563,3723878398533908756916214699156,3723869935610413541557664486549,3763492480381300689683561190550,3644650234838872628229737813144,2674044787859293618926168249497,4753961791930654664802058638491,4753999269073784576075503768732,4912455596463784758257938601117,3307908780684068547398021354656,3307908780684086572792720856225,4674761433972263605541853205666,2733473164185317259833700914340,4991683760158784831759117456549,4991683760158820860556136420518,3723878398533908756920509666471,3248480404358026903089242707112,3248480404358026903088705836201,3347527697054273456135469601962,3684259481425906158219732587691,5031297842006212819711761978540,4991683760158820886948710454446,4991683760158820886944415487151,4991683760158820886948711503024,3565412400770423373424913290417,4575694797429831507103957062834,3288099321908679299764377228468,4753999269073820613670764811445,4753999269073820613670763238582,4575714142308998702820921644215,4575714142308998702819847902392,4753999269073820613668615754937,4912455596463820795851050587322,4912437462133768681051288769723,4892646137688395506226247963836,3446574990340905884941785371837,4892646137836059539611008308414,4714380351523042100809141458111,4734189810298395324043813131456,3684259480983130226464554357953,3169281252668908119269104424130,3307908780684086572791647114436,3307908780684086572792722691269,2674006099871630507778622297286,3248480404358026903089244673223,3248461060364195340917863093448,3248480403177309174984658392265,3248480404357900795702069695690,4496476307207441694694159094987,4476647504438383016675817690316,3644649025913053013600563107021,26936159182022499016046890506032334,281816538773338265745710202053815702735,29856974740725743464459209144702160,25962722379003041012127721604519121,25962722369331634563314672255538386,3307929330356966659838521578707,34401264525766285732600836907078869,26936277996459205673996728802874582,26936278003712760627722096963097815,40891843652658051479112226904380632,40891873363220765035519318435796186,568963797014821114954235634052550570526768871799422604449333416370167312975509173681109935993002559739099,265862475865004575045682733644121642205,30506011848043777960030395153749215,26611551472501989533895802172478688,26611551472501989515868194491077857,16414290452791072162805967550126167650863584483,999812544253998590460794385441513639343217746919920868,35374939035030261663501614721930470,26936753373896771997313703469290728,29856964820279139505146324918506732,38944771949623418457329287430149357,212690516020814649356533831414234649838,30506011845625926320801142173078769,285803330275256584802972368094839117042,2874789851868243486443135362184751184418035,2204199261735438742481336073441957535893672991351666636695516902643979569232058184746874475767,30506011840787713996911619969029369,372203474579307724337596985681841820923,5531221893601067047596593882825090231511880957,29856974723799453788243505062515968,38944762012251852933385782236812545,29856974733472188510733840984478979,212690516020836410021178806148493481221,353584951541336113086410922290035365127,4753999269073712500876392699144,38944762012252295673273344550507786,2874788520043643710325391624171279861749003,2232717765525731053199826582625737471100609257222106297192369786015568443635316871592059639052,27098557110553816461373319267161358,1017796326450756385323303527610906519970856638473639185,40242836246231324721564265460569363,40242836246231324721562065900442900,25962752094399687247816819930993941,25962752094399687247816819124770070,2341268975356205881830385713793776831862039,3961659608259324773984574412056,2232717765525731069487395821343724764343638311726904202940790871619907082894461037820494255386,3288214172222996160144994604315,25962752094399687139712835882325276,2341280274929994897358997897899396608464157,30830530399283615249887734573471009,307072032922867508349105476205824906531,10544838505996790911257796658915108377841251429427411424549,372204367015233805325378681560091399463,38944762046106646003185838929745192,10544838505996790878585371873455051089480949450164382471467,26611383109028836191610010159289647,8141604095638547892120304075643675190909192072249525736757,2285680700788818179598479178649251325657683960683069779937670852977008929526363306250906408247,26854563988681688700292493863916856,200727544564406592507241439458740344122,40891873368057206742228918752417083,265862475865002155865607695309296112956,265862475865002153651944363268621473085,2918337352985941592883281858904180409832766,41216391921715633288841700593538368,281816538684205374434173162794622653762,2253088125167466402218184047634701275080860466384414799927492605787338828730149918951972050244,2308629786381926529147720057935600102413637,281815159004974888111430989679873496390,101248867491562818833801255342198914292288746921722165474497863,372204042546194121397460360335843202377,41964343434077515671583358318487119015909215471751606002810431728223851850,372203474559489802933572223882201470284,4991680133381362016668612302158,265862476172013705378482625205320029519,949721224271920299010164095463192272181455597105984792055932488577547701509772948249754619901300798428498,40891873368057206490011954241606995,353595011675925481313622101479824364884,2373973971095984761285114265297955621311829,200934009304173530858575412779088911579582168091571336923523846214638165804844765380646230,285803329839493228493781202322612229463,30506011840789780032247875438810456,30506011840789780518643240049317209,41216391921713714629284258033079642,212690516020836418285482280756957943131,34401432955729326045929113350575453,38182514112874553384027644815468784670641076261192730835439119761316742586750221509055940236541975042566115857760,107672989922924603427946649144337168615704443799778809363174755,40891873363221060201438896029603172,3248480404210543035688134415717,348928272010818129802198241841128772967,40891873363220765053538114991789416,41964343434077515671559410883274785456876090745899158254309677809013167466,40242836246231324307301269463537003,3049094187148236516265884678856758157972844,40242806545342526317200218160272751,40242836260739172444787531461334384,40242806545342526317202417183528305,26611393006504373730557868005102962,40242806545342526317239799772648820,11330096293040006539402480719477573655202960758,38944762012252443247225932884710775,3248480404358008888690196354425,4660951425145815124242740153671034377404616630556197500416968012826691702547576696765860562792581197153998203,156864157617870762744337563727712851324,5358087406120805716087221327229,397739251164516792961963392,446096283949101959950210435,311059148824482734066436835715903526276,2204272368433508889510187799013754236908977275400789407142877394916522326051190685680557397381,138253991962742876746046859520825103751,38182514074794517063891566599361524903413181506934936676996222335053544658388527036316265868295651976468188927368,26449272401930184010181749831210377,289791500574969112473386972039515608460,446104400660633770826765709,343615741612568149783125404800753407375,289791500535351403996074101564446774673,2232717765404121563067399881089391900534925163456494378224851190724044944773084699451596772759,79197345176,615378959296248039395661211,281816538773338266188432064228407645596,337644682622696886934710375181049501087,3836087548218650282393803440915119821295818145,28867913632688955832885666729829324611443595777443,25962128096455789640779783964759461,285803329829580036330057194135986017703,269415772397458143863466829732639541073837354066744745,40891873363220765341772897511544234,25962752096817538851017280993007021,212686865177196978851373818865549481390,200727545634048443732645679314963469744,3644650234838908665820970751410,22124680549787531966599505094049096421189522869,25962752096817538850997489246410167,157129178440825475785569305188822543174088672089529,30506011840789780536655439535543738,180786690857339584946068513695331816891,29856945013238510993142506262533564,35374384433056663080426609337603518,30506011845625926320801133582128576,27098557110553816461373319265326530,22717804237470210811408947867817411,3723877189608053087101741962693,372203474579310141894088338353777874375,30830530399283615249872344632399304,181245382982185712364823453995543567656016969897420,329669314529122173022133540928552867277,16415090826825700055800632573809323406120719822,38182550829012299155496851495544640395261319131324882401075999124951710030638594264517125130336632026829863818703,26936109645077081469344695127152080,281816538684202956582425836142583879121,3723878398533908730527935534547,3644650234838872628229469378005,30506011848043778176200975827375574,353584951580955029456525739244800513496,25962742186043669632272908510729689,353584951561122601090581810463697343963,25962752089563983933305310782461404,25963197680277837977869680838186462,186104251956814728986137381747525162463,30505942512518736502702754286441953,26611551472501694331934220267066850,1898643865285391834857851284582281761830494340298133148901988453218831844579097648377174463971,289786957275600183955413381805773592037,34401264526974473574346300805322214,27503601095998542153858805905069543,3288119872614595078127415236076,29856974740725743986867969826723309,350936555684355638941192705867319154159,25962742176372263093350481607529968,29856964820279139559226904380085745,27098557110553226165562959485933042,26936099727048771907200412662765044,29856974740725743986942745207379445,252563623901301424001009853841909650935,354245183993957794326849152608494523897,180789044280397931634582743388680099323,289791906767859638938543304787067803133,25962742176372263093370273354126846,212690516020836410021178788556307437055]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1667833216352913420821687640951845724392062268117571019874576586346736940883770181983688354462506859060481892658287558160372746345196798844117183953920401673704504941672037303903639960540906363352899723373359078776513568156007279796198447088300596096933523752741592855709145492637781434224166308669233361087716706285935278724649813419864753582652990924329461555569584278058261365834039652810605621645272538901265423366883145176768851567762405674813807170902691774645143491007154799663504000895937953029396422750131535889569138907626840489623600527652942181461404141511031237868374069811345555317079045752997326893184064749938881288718552838034024847634507075003576165654447976902851938904471447187350897340093670624540305849903565876046449514571429367086506872851095473444720035598529047386568564546086123883005781933618970093566324518253226071794488875096142321410056043700208159918260401094087912571128136618146722030998241014071326602131212734406517466085842046489261622755086619469106711862999773845967661175889662850054274360773326742580685193487301237572057964505144533860161693631129508641178658497684113854037795513743571613412842302951804385667524498960791077366273532506432731995221763301457249899394392796111723264174149707736386301935432888475201725274248463104150827885547515061713793915231450044018418325117485819055878783411543376883667021220494668090281793360971283654363328624713748934284440683109239403960504749775370674777012374011230901799726528688920663618846048608893214738338742531848434658834600786614928291116058668474919551641424908105925546224225142145382481906789786377384136933473678677489047515412552301625970753072081209731315894443159148982171983202143578092052504120289149989732186004080108530989325100533044236704929561807533815929185062467148545519667870116078306235340912618186355571292310162725331742926618362157325655707300480840177589014224268106602844662571551170691517628921169583188097242925020608436933533483598487472422769023171754768667901030706739425640311012361477385384094338065057163267638987912582894572278751938384966900083122591190235160248740021666795565272516273639950724682272933742650943544486199590472079419426107666654875082362123898133664217549208349550331265661570927392654630748572019613363983743080926518996667687483298311814879486912099253408503522830351852071363574927372793570225072855308409649423053021482293920139475504520893126848107946473778650533304108613372207593588994550941084641080162617750328120835062663470250509004240010860981418518127028065036954681911589143996292254253054757741711449849557400743167091648108417888284118101746030150599167666564071988049139005738023074604495530013855274424866518825759698622989802834322251430138486267742527718876476924051843325058226249928166888973705417677413912875669342567761658837384291281515552099212795368213558981613769809615335119965844525449861188682761601017805922366881157592483991669553081611493293911326073398972618650122822499042502315843016668456413328682134728967121735946602285023467270019441688760438114621826591359167494965909865284224081060764012142067782298746774618588255549576148095413258323752826336453841792888088217456228736929834097529810628898891261758655889762245203778252568646722568382047684202408855288942930476328646788036867054167125474896580913581469284590950934088929424725444451719824843891308250553895653695783217267675290257466476820283872610122408835363800240412549818002916311972928938350800495739342090773073592728419019076438518187403930156052672495504912013555867042656905064701925609229285503917031628337360300253208451822600726344604117186130174031288789694484929477888696013823787988632830646994087176876769866938945458970207141879591188655263937978525995915135480728087478185359817070962237347190751745003483004289204449619868165818033703899270701522686053417236698167206569318692063713033121914359795887486569235616171058873559926697363911476575656578446861132283460250510581253800612765086248649231331923634067314777137030927221874852097268415762468529435326145358228015731308492064820700713652231448119395193123216023457732186819873311279626722736414564302218441857512747566008742265243614923985590267327049131772593064596236201067477019461948142258374484498849147313259809722666949249027323116791429835754709648868447548419412758167424769359090426382606804015877384845377284016870745067215384086028198191777284558360218650152730)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [212690516010915964745421141548668556800,22124680539817591831485038769703506774580434437,25962752079892577412450068075025926,212690516010925636152086164764332398087,3307908780684068547398826661385,40891873368057206742191543141799435,30830520495764333570149508827223564,281816538684202956582497904731738084878,227315350279731086245170045999448266258,34401432877147376757435356195067412,354245183993957793293813470082250151446,41468604950067456087580,34401432955729326045929121403639331,3194238792169656857762122485787646950618856727655021361002959259134418627284735531,25962752021862366931282220647487025,186104252313359598467265745456709965362,2308629782568754283408842757536114598483508,204715715834672573900997489475398571573,28315135193648142646317009315632694,38944762012252738467188707616101943,30506011845625926320768148233295419,2177954044864248418350395662832740449392189,40891873363218994166107038874834494,35537218121318102842192608975623745,69453588502785780634061967047430489566255965795827954644694020552998939572205709677869865233520825922,40891873363218994328232227413595725,4991683760158820860555331114575,38944762031595994230822947792098896,2308639755673024554432259088073268546246225,904040344814216246511890287541567807235314452946589266,2308629781919647840565619933301245562066515,4912455596463658604682418624084,1287211729547928504647561370817046115738516938911127126,40242836246231324739686416377222743,40242836246231324739686415571916376,3644646608061341673967591003737,281815889647099267244372945263656179290,30506011840787713996911622384948829,22124517209599111930889837118966118070140540516,34888101777375073651259213396514405,2341300877396022094652780702639967132096102,10544766670267242479504170262067411754391035626378985215592,265862475835275876673440246468148991594,289792231296310772607553017854593472107,3169280052597579674625787074161,4912451970867007552095396337267,212690516010925636151978058582066206324,3723874771756197643273661879927,2341300879343272075559443289259857728181880,10544838510016188251533900306310942291436749129148376815230,4753995645838190659735691204223,2003795266946496588838275863450103894021765,2308641080357651632479820136886931633215112,285803573386873259675482277098955413129,25962762000337853134059480454010506,4753999269073820598275452966540,351586728002387962581041538487933834894,30506011848043777960030401059362449,3248491284690277327364642051733,42269383506330724808859309045880470,29856974740725743986883362989512343,1862167348761093205970323260641212109592216,22068687892318255800852101250422425,54455112777958980425370,27422946905149826026989546490664604,1898643865285391834857851284585572770945136752382443087267103154228797316310364808103871682205,19148456740462739592814643741038238,21905774882800077508576728058009248,23853123972658047144816119916893857,21905457970150020451226353882207906,36835133924361464071286379633546916,36835133924360283479665662222243493,3288105366537777359709937374888,3169277632975053047279622985385,3644649025912980896623501022890,25963197755239945819331059543709355,25963197755239945819309065552828077,3723877189607836879129082042030,32453915507237153225034192329905839,5308427139790646515001352918705,5199430377267353556949168985778,5437327665273008792122359420595,5348166961139943741889718916788,5467009204911340248280034842293,5397655544949697129464526444214,5516497788721093635854842369719,5437269626206829298261298419384,5358072899601013922925197596345,5318272621038750063339484911291,4991680133381109799695511459517,24502874092334789106400322591856318,29856974740725743968868964479964864,29856974740725743986867969558222529,34401432943640363051731204000978626,281816538684205374286563181407927277251,14117468280552814810171017594803908,11683341414609014684498372260435653,265862475855098636879760462186579236550,20121338831472439782021949282227911,19472222495993072064118043697125064,35374988619123491063346348387079881,2003795266946496588842850655980383863051978,265862476172011286936547585587996530379,204715715923878000761675388690687989452,568963797014870010283537616414921188648024491034692077687618165595590492308173525190643922820112952628941,5308116408388396331776202835703656451886126798,204621648525601571337586618223614160771671452456655,1287211731421223773748432406832740116984855020166190800,1287211731689061386545984753071077159515751818330379985,993848156205877428237179536917616913653569662451259090,115932766634755895875264171809471712912775341443601659186515196354911305863484149179729355365270984404,1676260544721728074391595157167801099542558120644515541,41964343434077515671559410883274785456875522759202093493273469692433209047,48552154674371923908312,3238702954436786276804773744030983107234512401766627337594110971393457269066471129,3149774629902527438719471227544310794003201053543415384411807546875379985503000282,55635704398676391728859,27422946905149825990960749471700701,26773830569670458164952863059580639,43893452080509369971880380652951264,3169280052007283877461758482145,36175689439178211602841282442540258445528613885666,1604372926958157698836743419768482128931013011853154019,4753999269073820613670762747621,186104251976636276724034412144899626727,186104251976636276724538826298281400040,136649938668,42269383506331905562609613042521837,180784175838518508550489500568850274031,4660466868015507101620386638751730677952970410228428130649970722122510354920863058639912423118353750630925000254560179952,117320226545,25962752096817538832985289760184051,22717804193947110634070183063885556,2373971973440353332822661843203198518171382,3644649025912530536666133599992,26611551472500956498200064340236028,30506011840789337598651277476894462,186104252313359593744520944820638881536,29207858387111308239065901912299265,364893450808846872976452720832508139266,26611551490636024402067829469484803,43242770778445114142980012639426308,40242836246231324613532849448195846,30506011840787713942842038577436423,186104252313341461628114156462893438729,30506011848043777960028198278010634,180786690887057399443330880924664698635,3723878398533908756912188167949,289786876145961771415217476801295685392,1644360053834293267727412465343777556862740,40242806545342526425350395924059925,2896563935017990779398043879188531699062550,37159692092101738279995128829875991,4714380351523042100796253968152,36672844918835354475021980060260121,36672854840489556052283616873846554,40242766921589124758391021220960027,2177945402042579981707936028535229224818461,2285680700788818201309827329277000674839441596160753383369032364099696391765902195958964066079,102286268192,281815159004974887521045105129060308774,3288119873500074831258585700137,212690516010925636151815924593944467242,9809162813379557668365207738423880430771185112591521814315,1595471651057511637145781069908116348316134054427727660,153395109024460804997003862575598428145088028808075243757949659971502928339525157144897525485207852845,24502874220488452527355665736472366,329668097554835392978500526735466338096,2341268975356205881830385299460412090521393,311059148874001544416061642570952480566,4912451969686127687807693788984,29856974723800044570458016686970683,30506011848043777960028193713592124,353584464634741726735062828236680894271,40242806535669791468611287131789120,200934009304173530858575412779088788979938898820489890845115349266980546274309532149389124,21905774902142890748511584419682117,32454083870705731396463146419361607,40891873363221060705883835736954696,22149460978615287249293143823652681,1256612733128382926473520546624596675865928932475558692356554789185701441628658216464797359325707257026380,24989711464845308805800154712643405,43243523518530599723453031593023311,2814900152450046574232880324222248418613072,265863855375867962913309200400767260497,29856964820279730287415817493976914,4991683760158784831759117424468,25962742118342052648240021454493526,3169280052597579674625787303768,348928596598719402675954264545849153370,26936277996459205673996728803039067,22717893406630182542727815610242908,301056916859746096622606176,26611551472500808888218682208196450,568964344695344838688612089107159970592083644473990480179868627097566684109212252365816949804936318457699,73348596419527750457191,8029210258143395572575752797456063657709016939,38944762012252443301271327436412782,1229689317044194714194004864570740631023213463319483362246444237986341734197821365646499943096347460933489,38944762012252443229207136328718194,3049090863753708684814371241263970011649907,247185070290283689241634067524487337664953228767302555187042840782666638514576228986165109,40080557174451183692190109838808950,40891873363220765215667701577127807,40242836246231324793692236832839552,446097317110909466358945666,24989711411647997950219589423765381,40288013329350044784522,2308629782568823608051042648757317378774923,281815158995071367797147947480680503182,10294171509787712864408373977886704247732389207141240723629534063708041566473004020191850086615778853619799951,44715231907040337172368,211377797268779051006446545657916237177720385909893519531329434446359154729673825947785106,11330145295695090796410666288185233365271648149,18824324433768419273541641257097110,281815158925745516080961155106438649751,42269215117471162128203851665414040,9220415168011133331587469989612308825104283777766272047001,37970849813664483375029323817424796,4753999269073784573876480513949,38944762041267400769710189517477790,3248480404210434936088977512352,30506001937269170889504483959412641,272548555362027716455016499511080805721127305147165580299039170563208087158464943724730274,289791500822561956476607513468725761955,21986785683805287798545153555273637,3179183572912907672899575453610,26043871829302538359198280382486447,47371563053654512605104,13732465152881297704364014811889153839608921599601142273972,30506011848043778176200983613020085,212690516020836410021160769756261554102,203391599669690787708135267567518455736,253903155390880393487114028083395925945,348932653486757012514218377358037030844,25962682755250377268998695906449341,281815158995067740428888890052562917310,3773490297352181487535102891968,25962722379003040868005932969007043,164843095365997562055793276340720113605,2308643078743004110782889855404146357966790,47375868976516587853767,37930559327922571188170,2308643074767632011754536439023543803713483,204715715834702798374779566687769106380,186104251986539797038443566128775206861,47375868976515513849807,167497332061711025497335213353482360785,47374355643907492681684,253903155390880393487114028084201232341,2099763927886437872923593250775,44541984052677983956524303715145688,520872248192074552807258385826166412318535272894830557,3169277632975053034082530236386,3169281252668854067275066939364,2009142084206316353665429595411869469874149,3248457433439234608620227500007,3723874771756449818464516478952,30830530399284352705286530546440169,34888131550802225155689387042215914,3723878398533656487157964773355,1481069051069654847481852208435033685628908,14317906064598445457302235729657074926240241645,1256566253950250948898005654186422580523740409386557056620309664437728937322955120274081602104154690951151,124242269616291875014793289422801062073592977823728,3564773477729068683117549637815448255749320678585071165929223527959740642132531185,2060145019191591904061881325554,2060145019929749903983484868595,181448059778641439907432735099429427188,1125543340671128423985212530465956086749541596939687926,37971087502988024648448987171002360,220665883629064880959728941110247462906,539746387153924150805006531880291308184850249113023757987965147133,350926333013140101358080030046031255550,151207858299677793072631360348480806779734859377182031321523889365092975340325781221674012308184799231]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 578282663817039415750110209384515883690623479126057157890414285996895000754075383634544993876416496378889331648012920318299412060913370562330519538970698961384810505929593158520645369392441080191567222734482993801987065498221371183879355825577735898362231716179091361345216569420312846353374397852910863303025552565718802737041413420646718950007666831709173549891346241221469097984645216369163318193776238332151392723522177701637496869046119271237148003092173571885512466884269780919750547669396041494308139547054219720006151036811177919621539145212158358824253205786045689633700938500608680454973882679904501481492404618294524045112892298795168626591251723504720429313429152421868740984208904738728593540626692488121248305236466361700635997167770213511950270713901042902162228542137724879664379056235421292714826972073645042933206805835587285311357595863354098090682278468470716043476275787260708995082849668918194700025157442106338792763208306372696704080700593417146693367580397407348983808438207679585791658169464755568062863570939463275899897154393367655454788296806608733218095320083948815311218508382017604309712581593899347615367030988153139126211157722161907244019907429410730712759904577795731141029468486033193075007543207639075627151081122338743889827843590419571271245916007339373724686442796754278037144519411337202461607115490942829891790583923451934548951360469435793767294894751800127780620545221453408424366822475676665523609559546438012311941085715346174373806610824026042708391188281640818513989083240052097547518128621747764062708227112923520459100850832645322526150677690494682748626361845774669693379644811293570311981683800336014140153342521088506859510154276547304058742891203655077547364679331563423318880368911334014239848213496090803137355991474296601206829224953475549748876381233586888325846290229715676983538268058754381176987851241544722103444228109374330720211043711341069767910207173645709011592595630542001724113427837040782647779851140522256919103941312073430679646534971859376878991423285307250827021671998222093938185564812877541894736891909750635372174278108804341660665516317921924502872345115783320944627977292009459632847603092913845079761540224658731736889311345169440180534949620968390850389937760176456208658131826614772178258623921812625238082969277528958258729488574444607360079665012866614191546188721186214288319230555578956887067812676172133213296580299680078044732642764684088807137240625715093961407206070637225408255614819410801559165155226734882838647192095398576434312482716069585365976233791776115489073092901247033085438275569221967192072814407468946357681023685220536334546692391246345971673554555308139031036417093246230325607810164997783149629364564844639953783334944013768696755601804868441726758319189930302193904703823566962315197924109580954524668063858944080780207335132853758355490590885292244021960767670098395573901566360626388777892369049838815032917400355842444741741946337201614284110731227266907683553964978646636379883481396534365721099505774838826092246549118100897797325268714468273870381723331102692693557375122287094412510691266608253930435927044644418615183671619886358286602820138213289616828644718485815882249956662739898862270128388164064778686067512274805793871225422643204247916536543139796931532314157174393637011315895624248841273564375712539789137187388936114086623368253947329488596283875148234817011485183866240015628975262075146028212891984485858174100301023712122809284164431126040281807143687184116603275143347138603230597235041796528104385734016408919393944619651880510173352196940520446963676615253517321590259612709591356169295566279868647838971525957876599729924470526487207791496847701253642356767717536192801737273307604263792367031684058927569730279499074048249871859458181987548069621574255506778741303013358425257401198888062474883177626300319085849492388355286484413128979594665532696647832428253671052890704801558329852967627220434085066764200568324257015115330551186512470200786053940320309606204760488141601365773122158770012530586051043416985937053899094004845751760806453513387722698835109218831964728530481723822681854015697436058935035886574223483811464111841146735012264749658545768)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [38944762031595994212804151236106240,26611719850481367213785215750379521,11419359166854344964533646812591628272311932934,980554908393378670689491458057,221991379800125964548475226141070137354,167499928180405556846685500115184261132,159524560086853817837866151363186268174,103139257069792191489601470784886516839439245371817924941645853616823364556817,61845524956916882619992612802225418890183101040519509305764703835725928466,13143681514011552953858130199951982725437948920181880723478,23550278466502216939998930227277728624161396759,40242806535669791468540917581387800,167497575985475619003102206428257196057,1023782637246374174374468139226923248000974142375565340,249905167909731594173447424219434096669,2249014053214797422808641578925619501341077747736492731076377210198130532883741168950475266078,2874788522477691342063081152862347763980319,26936109643867417779956117622102049,1377625206665916067359056995667181249959970,2285680700910427691446339945550233922710992805879742147055498141106624704937103567900157712420,3763488853012987520906568308774,3288235933625348744044010313767,282480259840127418054408643319870986283,66690969631197032296141588486259545276733544048763995127126064,227315350190570389196951915093632981042,1069699889406013868998261839925,1486409877147907927196495103754901710280759,38944762046103104174287089580906552,83086567264701361609020360454845110333,4753995642296361760984998615103,3049098175319041318000252251892515230259264,2911754666534079754208972740673,13470597561010530459162751004985725625084090434,3836114778784994564571212357823830638083545155,23951844287359135757048845456521149511834376261,247185070290283686591323013981060731799158396670096860292677158895754145698461972737857606,18956123469228625498762482120811265660186368072,3228691499240032483407235749963,289791501119667565757524818067067639885,253152949127201125082345437606923302019322718532497508056998824586220932937723194679007311,50420795537760240583933042384109827473622100230594404563621968,300348321660190489447644141252701517784835227203164464583870132902714304206931,38944762046103104174284890556078164,27098388731364037204317985048860757,107872582255900302834487325184452403236723410082016867417036889,303475802705556403893311579,34400709911701510600104263862720604,353595012795028115630153512276848646238,3288099321908715335158465960032,3288235932887515029690030364769,41216362206317806371462094016387170,102811732302216872520252077018536962730676708987778165481679853995218280582573719634331247209548454000,3169277634155644630605316528241,21905626349338176376777806958401650,40242836260739172444785331632642165,30506011840789780032247877854730358,34400789148326948323602030658853107,25962742186043669524162322023094517,8478221253777267213504952207964190129570981634900881914814218752654774881439829695310880016243079,36663600013810268202193022739620569511224959097976106096450075137488820618,289791906777763158809924318839562705293,12359313232959697640099936883613318500259034929358932547982,34400779250852148744550669750638991,265864829109788672645582608886605027731,30830500683885788242436133570353556,3307908780684068553995091122581,3248480403915251002112605723030,3248459852176353591022632311192,38944732330706457938608985564256668,2177945404801116462586411520497713007827358,272548555347196378149971194636319506508491068824827767588654210710063847915432557352360353,2308641084819890700932639740295612485343650,4753999269073784576075235334563,19472222506878865271443247440501160,25513157709174282682218376104739414928141933905928956340705710,311059148874001544416061396259139393968,200728275761249002707384825279825779122,4660951425145815071275826000898623645436179383170768637328640421759455010981513215591185796935398309017459123,22717804271320576698633721934518708,107673039001695123204156973416685024460807114910776816868727221,3248480404210452950499029424567,7405826668990339655455143555888901741899178205972399233465,1017796326450663813898155357799849828476367701811501500,26936753373896624423361110571653566,26936753373896624423361109497649600,26936753373896624423361113792879042,167499604147192101635728553459038296516,1383003664255448561511985237838963123902946215083481543,2341300876746955265890076960502016124557769,2852989180669461425902186087012171017165258,167493032161160870706969569493859604942,356242920626311558480870442357241289168,40242766921589124632175881371556306,6179569832149322913299763492927815111341233184056274065879,27098557082746899278730761104464344,85175122133508940499292995526119079468504206339053162094402012,26936109630568790988305223232166365,167497575985478037445631721211962857951,22068687848796336359231651895089632,29856964820279729855037263354239457,281811183622982010850828977440264821218,167502118710377494376185930094495570406,22123651523946181098136961205594895231470705128,4536115777825301100790985169386,34400779244806634040559831465859563,167494411364960720381014771497918306797,1372173377229353149642656664994592333404657,720787244970837234598457892904334701554910863169923779851371452916,10939460617961789805334484926637682003122271791059694582545277556400946591821741952023114088679467578069773462152511704758609183268863688593933343228,25963197756447100751516811624716798,85173896062226169239342716129217179107874030350674010454137343]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 319351408102626188240547587422791059367916760630678461537822172005660480991414744338189736476388274359011792285374098750418104994404372677889301013208421859987056247424891501837324594805878276855944969900950253328431208784125299552508273015829947579090248728943645599132362779669019315513114097387454111917346279701887575999343995802767430344268018827141280799911910462300142207287604834431556814386743925655165875294791854203171024798147307451415653818334388783191948354419420801883269013206512957997255493455010638224770561858169017257888387340808911822867793509225847658824809461360106135488674729697906615554841957929756614331799473668716637804509593858638728854767895345850998147750882910042127919848938639465766454649630134242480009696566874512266127124949800095612264010166269808279787957022533003203997562917039274011364172438546193414096320496876676593118006555489776235281877909421597872243335023372471977907557529304680476469505477124142995755804173729960004904336909180363406552520722308479816981827138293068763936061685398592851307065147602510164003117005552492878659687971710089889688714563580145320931201703503435580856439673300565079099661374918579997628904701054197424946951228693111007951777599458112369626730549063322481357469922624712074065717082617732109841041008197273924506135972681857027191254153917386844199606350418932590611814986348246389417115823746441765091189805849804869155581254944234762812836641730366644897143752534309716674748174582072556093020652822761842385466347095109964061690431641379316611030562653870105083081051913005170455298555495710964449408533932487990714508118560085479673721540933736776263803686606709606852589272773750589738789618350154205144983878407639936235039904485147505625251652149596405832451378604976538538508536292129829840704983687488802203834680659080748338242633692900643107836046053309090757674884333567379497126671266403675078312899922759112744817559314154439700436929720384187654208299962767566340848284941523165068158582145892388661065477324414412874805810844046440454322997042231570727057527314221629673274059740238687813009459833347993952805113596013520919109302243185626350548073681070419082225293573204089746618116937317485803505290071469463400953849340999287184748161619589818644059657118538244221352238743778119077007188917840645202444095545935606370246065837774881519538616124045697083501327853436850871609531596755434711599123488855401148613040663689424943137205120593741014442682000522043374452798869916160866232607137441081693780727143703795052767618709813836383208969972708146440853591707188923287285398529589588728250576015784765566911697406431322720849923576811973459794019114624795339918311184050937145767649909592558404733682900777009456691199990909065097555761781421466726929095696295789227899121427784552483769836884766318507600582327169912506371244261603169570045748466372769762576580355837443031955397437941531557409568074606246844384532278532021451385476843025381431533738995981738472768242996581748292691153754895580720506086198211734121310478756845200737049120429145049451022124811648598759524406666937646833815042131779448764968573310760465473204275755411122004512605565047632229029790712210704732678148579772891415134743791642114939202)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [265863855068857623359001335084450585094,921570136329438242433468261916099306944085352131808833627187747336,281811183622982011441178835392545430025,40891873363218994328236625460173375,40891873363218994328232226607897153,24117587160325334129343725843839221607292303678029,69453621983519533337600374913696527074420713751412563421746490677823069990438245524908273796013726453,38182532481019269972888830893221904500707688313194042849191177520792378791010395383127064861884933779501049027346,38483182629838483028345362503911393108537429425297456956351994434995918768403052196270820351502557318758457776922,69453621983519533337793061996886293379695301456243103372309289820331395429218318483721860956502989602,4660953671999422604112404597111069405735004640354901300190855907481965930497529726878111808895409683324574501,60128782386027350091624833374138485278412853300713812997321743709675675711693060949824786250695275086674386852663,4660953671999422604112406054186849132192510517311010095504191578917263358575118581927681177441381802380991437,171958839053580244383747110404271904511953249351739897061902421350138228375825408058236147754863503850386902398034938509517757420,312791306084509859616837170635893520582084182763852300571871260035060248100625468419526453633591523021167132982483966,2430960849251397380950906456104484425928219933921183567630560159292082680980675583]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 323243525958599984747485326285433973223397878839940569724285926161031990903995387970390588286693777336519889755358989843609362429315801752018558919461079152034384164734444826637093832188288748258729343639734659109151223616507117571467802750022651860291371031038007499655993818137559724907398630556665258821294443606826495181550237942360373074009525346730536883916179638299375875949688822990367483553555676257769480901721893817850349107167138542539296021684052396778170557139080800416303799891319562420627861068992741335162495811414867028156956628391492377378043689726015159545742711559515812305804733593763544981601654719563995329334732075543589729884319254627743190335705486771299230065408277738735633382123435814861654184593280097741289096246589687280906830652274862328052197245807720383885389486541931904482224113188585549828764417344535773122023464264947994282443269548660100688012883767775905154484708357138354289911664319480747577350592543425289882517055482346877258573522772549008187058536996259948992659724284009525552696317689112723983123555879666384601608737159666561739134593109455484907085177151691438540096165165258196996964470043009244146781613646904650253149755507526580163999738939144268558228171743820723825590329333800016752342486875040734776332561449937336388546215586728112483468682091764562538280584483098661831504663605418888053305347868379690441683288343710990151873394660226625440785045516311290063964565647834026917199276499314411451088155467850087751210811665702267331839741249931290736521174012061729939738485565553681183726322576877009702058223244761351333249004144699571075635187926493687234919279024988347015644839077742536230625693927472938150911460076247017818033788239882489943100579963696301464754982732494030129687098523030093139404902436503429908517086106958391712152405694158675147087055475051523810344076304855802455598329688601080008611514040792161141986996175647570103676246596576983212521620028021757302732503137609892348437085671624469096812209214729959279627405872959658742167676442200970319477218303927347293502531670050609332009339652446700361952378376100834404956832792805615611084125010639589132073502112083873067026684216328402177409008723349526197961441806712545671017631866448425720844749013686167341151506797527639104418864328006917346587784803483743375474925572807858004900023735295749893402739781186917893233285916542267219635005489831063695392107434170620666917162991955031286676182116440534712897070871262325900046950498351551117107109930160797685554153240797333879795943897186490137219362707664494609377641774595972320739265422720893939554387829383767035865593936487845615616062962308719171347098406258279801405151098636078139872141350008562799770150390857787374850813829831719714954155842093931654957063997185978964792035013319188)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20277547823845962558941242378821745286276923597665490626729029445544685070408526961687,1484751216127785373920747068845963134423286490103028832,29856964820279729837040461594139792,116933601937926906882782451130246118097861403417749,8478225339785099284375045765832095590139247284107978933318663412820198973442168553100887042661770,289786876145964189709578563828674338188,43486684641930401233451228752944526,13070103765463135331502226614322835946057890073998031691152,26611551471292030678585439728967061,353584464723875827563219691251489119638,5877887139399834095167569058277644270212371261613808637725921553685912,200727545634010967032489831789606673818,121319354978374359577964099074269142554329829449116,2430960849251397380952111733197464629796139082153449255554891886040827269019180446,26611640619901001400292555427683744,18323798731626827886821674861587875838299739907973835242900665538514161688603853867551487637101985,921583801359314651065495956518384289653549538930597951556893973923,5268819102129108300886286179748,1383005125890874026729080467310815207747940216016903591,281816538773337057115110561200664223144,29856964820278696837386727805328810,329669314529122175530890734953051889067,24345952098992207974800311865925354845954008747097427880559624769216086675989774245293,26167204185453828978787307403572403823489026839398115713798527405737428055753157811631,24345952098992207974800311865925354848511815045610685586076282589285731741821160955313,895967350459652997957271244291624287221340562658384099108950269263082906756629376542792035794407163174326,281815158995071367797147947480680504759,231768049961600206094532140278690532633863431434658162260174644157120943431094361580674490,14185323849530064705952744383585023400774930540974612527457933614635308360824665425151618061966781,1898643865285391834857851325022201762556454032298655779431434463674548478389956370032589839806,576324388217209335623106209571640950476678949383970345372697037916463642624956133464621614789730411161437122048335295,2967429077461865220762482914508515754778049,184168653947468969907482902356989914389424039927235,3268310416200443119517873315269,2177973983284185192088931761632634967268806,80356661767205336419247791762621884832238187176470805066390984,43242859934308968200162970861477322,204715715834672573900997509266607873483,3248500954916242623680628399565,3308045391662868248526655528398,186104251956814730314302955054612880847,312791155594304672813306247226777932784864327846487571492061982066572758346269969585367455892337007086831338382269907,289791501119667565757524826864502840788,2674044787859239593324167929301,536890516939992131396158863089258670836481601579792741511868556588962322965598189494044343039856181349638298136583638,690826548481611148966382268727297865841781649681209005257154116523436481398706409165556482915009520767022990012980698,8141604117560938647612656664960098464539896412902682369500,40891843652660117640569063149837789,354246563187936337726579473214343552479,34401432941222511394496344577285604,17752411424510602184192981357422851784478039532,40242806545342526425341584798555629,95710663401692928887779028359610277360,95714720359055175908023576187799870962,69453588510943375320240904107131049753392761236056618515452806906393614537988564377722069994703003123,999812545012223927210835572253728060613262038123257332,69453588567986350900782777579211853251317521641475406320591183767314204875531088935622278927884590581,575683852328206625486275691260264062033382154198421149060800280673717151263013672730143199486239364455929,547813570400717176061903369841779838488218579247832571,166112882534065883735658650507674834475765491649787008379571216890665278539718480984514047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1460875402843114396233245080693025360987180119335081223867093958540470034978981450238897630040664423442836758645981907939127444273116910452157133364986256360112248951427744086256297894825146387681202629316919777048441340624785728000942545510333599194776486076770094189959290516906483747273953006859333965381542788387490329282843050969741446202855931148514513420834788661435249116882299301314418250246979766414367721155947233089374640801238824808073140599558505949548968035564645414621067210286043659929672396733969483379334712973099187373952214175512205365791208557810659195861826577850939687517894840397141177327617884034984955226883447609804446272403820128543008099453495263619051159081974917415257767895495968601829583542344039395535896306527446591718408543029326584135940473668026115669934878153191890599367715389845100650913044523262525494730893784617349304884899455654472536103113816428179374227985040195652585228670722604282786174401191922260878524352591028528296568550313995404242701870213857935166046918065885158547168060390810072499353449217094168277185043216620114741400737770389747759923692591044797806590982680450472363017625183329204630514206212849141324266000317782642419845435729148402781940610427083346138315601503506933785440526924615761876392535967067187764243882060606584856028423773063228639883222233099756982378171759659211690785077901240849153911252954243712065081381582827196689890147609830041251859514713511937870884521150584339467862713106280924041618116358011062229352001251019973360754699642654532460098822469360508898032938261946531539382962231645920369217570073539765177580947389466948559085490897060219325968463105078626678350386450090265126558827358963122427476331969811909250089638131298305940029633732539112428073315365847497709306967339737818087640484244861873310172477612980605219384528616100762739524000786035088438093934452547845112665626412305583317322515159929446539698096510753644150080355017492714659341598582566862545843708453049087219299761489142713132455281424226471272827064912346836696879460241625661330462299078735573148824820375300170112408440848527585370779782745051683169683713267971419739216225224329092412926075827977773272090774083319920545411716169836135073073520544330151645947193347799017185639955763017980793317588523292923499640115961970979099031894457509933051780252785881630562381859214111242650948939046371465373022477416372353637154418498350535832503285599067161596202280247234749536105992726079202024892053614910284212741794149363185083659350014256758351952992783915464402653680788883402324476635937808825328393451238743298479582790921776820594341442111922813845544998345392927963311807127047701946668828219992333532252846254973412840847813134623382664142603748375724463333988579442297956273891259585427439347306496135644529472406887871489242481420166748064238386997795539743935192802894706911418844524687806168902702153509119168287746616520860320827758505676373763409698793789448984733930925891689218873348873096)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [194748527886597060954438363504550474099199276326481,38944762031595994302880543442181820,610769278558242982471015792687428743039971417282707861980439013565979746553807312117640746229456403104243035203018495,225985959668106341627312955155345448705,618778016708024957089659297463383563821025063693919236672551722760,30506011840789485370735858452012809,3644777174116057581337192177422,1400961865891750084465633453931906459156453945992716049,8478221253777267213504047140366522963777027480007151301738460221014276685585044010078411648245682,38944762046103104120243892710252467,289791906470754029510015992413751484340,26612591361477507165199202326421429,1604408734238964923575778960157139717014373053010911163,19179936782975833864698083022337243044352794556,591068576128544780360652832894323705004540424920507586784647725096622859167988585853090768630826479097308616862048189,281811183622982011441178769421579329473,76360477402573207208440233448078914109083283919109945592068876964303836741406751227093918360465238664669607075778,625545030881872990389560292127590579408779110720908024927760667950873156528544249072243849038157005532447470503698372,181446518226377461109133404569010806727,61846091115797093430004476394898834823089169921600185867659904880554745800,568963797815975158644947626012898957714824725874973896809674375042909026754457400987154396594131414654921,7549502557614742061557219053118913646021049719499101046690617069313994,1595389806252153703421801825166832420255186735115378635,30506001937267399695828636403507148,26611551472500956390102677898502094,2971917980834009762548866194570966167540578357096991478047200697839225418376060881,2971917980834009762548866194570966168031221974054018862238063569806083912964546515,60127351070435823495403792425399087788286290308950222536135498857564429405707366188485677482328515773706520338388,40888090232352581692431310604208813089366461693080860982384477799228728644450545603821240245113736473829835907029,7339764534965310485278783255053599583531041297477467284019194170569981871226667396506908859928415922659893206,4991221952191477257376868970240333629073054405893659787930641317179492134865377011680556659942528671344074711,4912451969686253841373817511896,7339764534965644241409744297610884523110874377733693754688457957091429854787963016022093430032063223111458777,9078979841781760582992990694475035759884220907940579832736564828876881866389693168165225393922010,5278669425574825219746456313819,100895417901870202278895169272940651999878717027429430782064948328491215209812540154708119225261727708,826535263452120697068709226683929821183006449888701896966676056707000034998784328948106818500486597025757,492563259969010266074347867550361539771182945214118826883366921357962302067488723603166377366439981047552977894744030,492563259969010266074347867550361539771178421754214369840200373120518783731355885373368959395615932225470987994505183,492563259969010266074347867550361539771182945214118830175179505022503881515198069764037968633172813811604101009612768,4991221952191477257376868970240333629073054405893659787888729103796485637398942010462941475833047495081041889,60127351070435823495403792425520534244967426583491630420738876897274628832843199170929154326219297992227126616034,492563259969010266074347965331569787927840273178693923560340466176187584017395678038912059699530260715721751231832035,60127351070435823495403804361763875302902718400228042120628110089907485256195122317144269769359077682375938908132,60127351070435823495301937145319708610942913032393682424674164879085430940538192584342183869443780608947124281317,4753995645838190659735422771174,60127351070435823495403804361763875302903270580395451421144919034882849678951452622377552864481952364329441533927,30830500683885788242436133569863656,609280023460873688644637325468790726205206836656940892076260876928281938159050538386589535624151305396201,29856964820279729855037263085740010,63885019202873956660026973316626814546703810478481353311158009047237666368142711198750212220948584938679721631723,40242836246231177039593454716755948,45191318283739038639238790670098413,5659071313056726954894351014891372217860173571495843911906240391563001259075267805089245812596705356937625473056067657710,5003601702053354452003177207276922252825786083910856936397511619869082788493532964263490591500298101020267883873970528239,265863855058951685193079063626908180464,993848158881901505218739533760214541955515054213406705,568963797014870003817849853625320269218283616109712968423906301451640700857238041648813507066062307106802,14274121330313343125339654678985121838117855219,4035078225666223844109835560475036096639372471630913410131815001109202017934095291031357554144483219658852683420136480756,2967430407258006159068145383198879702982645,137395427328017941342563295300609867774393012199414,181244044937473800445998296173915076438564757053431,270801414913318285522715359422616716416235852344001504017274093740994583961523763404967354593256345095205291722820267296338059256,1508705228632775590832511816707015457364425294203854841,1604372927047349790595286711486562143741789004607463418,112496354532402129203304231190930091179697918961398017936498683,4475537111060823755150515471145089051663203014889661388726815812591612,2430960849251397399053063745382322409295657136524179589655576473022679040506568701,3772272901642339305316588842951016986622380491105899056687931518501920970447298558,5308433183386240469683058155519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1242150973548069950367020809825912069070986796970340598108453416792650481374155254127375956120111657325449788958771825312045490016277054334417129470751816140410955115063997962336230560418657020867197669166923270249156380190338130355513890183057221456348120572095396337225805213742607820022134116551181294488318798713361762807413883866189938069206428436098096233564394267161157236263105615636221176668713604366780315138912909795318903239968744002025086097288101713619303944409810854937339112543374356130947302576942512053978101496905608308969254244417265714735294716426186264272386448349590068366375659856310444314215164774437487497914023730988337281819543819184588752806025157365168534613976498239912536994684608031207143428498423325862411497742716529420482552497656071834868560445169149748139679089943337971670613672554966741244561883953366835157179212109023386600605705501282316544382351060827591582145811791723000896940787710722188218209989927146426513835532846274720457562820166162065122814067157714082161571438667988074899918904702835612859456579986831530045515021316778758309113901792668406368068919086415006715306537957025069494657990669150660154804099511572543141128221724001576625912835933283401243542139473443886514293991183541375272838667582326773695270870356790808895186595989109628523102791107011973000926202267551049691251624025006949181498967212410404799472738358940657534806172178274438063018885014518982967486520858427712568882155738903728531114966054415837329481856396956096081132547467243948920232465634911293835530587307300378249735829007804211527430659245778166216954842602781891703384614320839718161619715629079022626521667922578774897384783207594098166931714260553865934626670433089383164462605539241762151321950329251911438560464461925854716544502565996016527443312752532757299036257706158850694809608139011168819977487050433730187059125091275493237541705824413517165205767114969506230835840088364391302056802208021280901078549435504641138372507572131387704510075049761571293505814660906611722676288231306209733663139764185895313366325601828947782437848579666879322891358989573159869483772195504574230940876010074859697006515904471682814645138565054170645571823911504729220648427606940505938335653572876070452649616906898639988915451087887289379388045306821785686093426892807714113497314695757216838561492322962089565020379197954512790641262166005398830980557566257396735959623811542159856704849810699910490678058148639961053379678822161819254182579432228537736641984852915827750044361516200331187489357064990672119179414500264236514645420812669467579631523901402722046527108457335807739997919987904760248118893938620027058477132034641808668317097234996020351377434561750102013485183118517802376588001241291190183502779168811296526352805231478928359159252016272802483805981809807572728605806709042146948164989014194685996224341022480771609195249265049857098380643527034690893397469358291418882828558974827677961926114249813871670693502080421404672853052486616775551379477086060485603203634981659229142707127259191975905)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2313979915028008040275751801677381080555520,7339764534965310485266349688476131860492708843999421274839075878402801149448555541499012865650795031675641857,2944041401406901138835904033671779979748286466,22124517204281469781004442167215627727972868099,195846304571209691234776208689040940844425784270852,539746387423667312336533672536162762918607707192265370283100184582,3000369816056324224629541156875676999134215227966117989148664726534913674417994568063576156815126740644999270320050769163047297392649,4991683760158784831758849024010,281816538674301853677060103835632279563,397747368002151592428150797,2896598495838376544081034305819939920322577,25962752094399687247799226938990612,4150382942559107836660197150758773904096379496397324728260969243020641668600963098,1287211731689061386546633809990270787535718814485585947,6770976878199772750386865984994753095131188837488245939909099139465415316450606012520397317313394689179754525,568963797815975158644947848335519544756253004684758410131218201881486928294740990558832216537463965982750,40888090232352581692431310604208813089366461693080860982384474806073375390763363370395800451523140732414570111009,575683852328296263029077746300196255083057752948806589771741048300862873107222471725255339487163349835810,30830530399283614961624373072928803,7225884459096921324387731661183526510312253815100340573623587130417196,72151889094243864628509955381298320507296706519624457939436682743050731998688871299035137920480293385924241367085,84326733843336853695520179724453650207549628845594687633365706424339473940716559601577588537700095847834115907630,30506011848043778158188784126795828,84332219898752645305340547182776077518304896528897450625650400673416714424615612633356654469961376623161720184895,13070103765463135331502226938910752933639117512372444569683,44707944967666227636222953763814265421427136692497241794186414864364039753010843569086440074485672157122792601131710396080213,30506011840789337292349319621025887,30506011840787271275027462660726880,26936109630568790988305232090538100,70273907754914997984717939052960973258260482684224616150271353415885874759775699507611662952786141506,2285714021627975556366571184492304391313068630734586090622398253420018056927821838347674624327,199442039594950504747552676833840280529129533469405226043906362553691353119056679945412938,18912295173486241976907161771439124674040308043,21905774932366479032794878293680460,10714344916158707364826679188261099097626597786823309000989661620718839179042923520904640203956563,1595471651815824086181754016966977393485680878293197140,9101171472046152681887956761727749021898147786066057094670794541910180624356754646152654885064996320691986773,26043871814788640896704110308794715,63735941799560398057298873785418818015669956157193738930446140853528930775835748529212260229255350109032356618595,5890273409659585289940247125986270849753276668083848914138700798351333172134258770996781316844520921014313465,522124835221998780885392374049653512501505432116270007682250962306622785871746981150491261306563814434255426866487807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 362226523658360432116021354576673312248871889897279480365938086111673877776655856220772979269644603496250625825397064790356082452860677250284321880166654107587321672705450552736880860530493433634621898215387737712735623420516069140693110984097234491462234257884260658038282281833747516930127781104459862957583365547113378044384209187645930774803304415356541597381057366188220757733151122936498780767627261355253959240617919001320562988871106742140257111711366800679969041607401448362452415935294639066901013236680483903110088379572675106877501302828494965347073894431238922235349909600141635985678152936253607413782858805868937001784483619092186829910016876705607116538403958716129577952776987418243679947060559348773788244964252714768390290697886050172577740531495380835352486371759347737663747843224928542032540498750906149440282243804720001803561391271397250521491617122207953579611736887533280597354380858247106503316005326688373404542210685074781533343917944736660712684256472805703725991249866530990458483625442638438040805256736438957953712052676758240026361358560112800844118687456864854337153656888056405802874270792569061264059391762821381935173848657613843448084363775104670086792678970682483855872022918942916365625270960756396601961607624289478100783911687136210512059145171734622581487438661434822554764532602485925232548416695905462213481394234238153462088171979211067669809547723140612820125931277896174782678813458795156957467676233270655582485230618318895901088693473851365715272004162087537922934734856422586491587247583701695765772655224673920064963304641082400633436964337951609797579480772104942313045523355823675476778447564274951431873725400094977269137207388660812602649422208938939582997788958694121430773310190962480710494254441729717528386936245924970734402146637844670444600193343599537671393421883596100254010455349623739328799019229319241233725590356019821358158244352386071275413137822906435437185127493852793232302960960904293176311192571495993407890574175520148952000983676065160883287331042746474524269927365799977691922753839017765051529535782565941186549739082724971238140897609565715694518456500614182388142730567131780341737205036606411686678300830645940147677702148859195218279016298233647925708081983100707166931981657340529026570907574843160515817249785247309202180883860189727902330740999325932733252031073689828428010880621528727557490847282901278034225412845283510880311078760231924110106837050208703479550864010978720982915586219634714881958274270065551375203228533284640255987028524043537326086450425206852721041031082163525502346095357139286639713428711927479497345951945496063215026009369857335817263518889034723375796795364735227854122660161597962204899066689402746968336889448076513637920707198590043230816812707936117220547117529760669153069474676296502299270704247312632789814600380486978943618404273969398636686918268045831866770299991637195762500449368114399475719330290702725578479787618230562)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [43893620448823244052956347889721939,610769278558242982470815523531455715859217453110417891915481757827704807617034328721501326607222477632384738655314524,37159860451947081091712515110773541,1307903432148279707620444236848278698440746800149329592240855814588625959317722063602945467189,281815159004974888111431009471082799927,186104252313359596696378314380592456510,736946020677911906374328572157560949731901386126968792477618296397970454787755143268739184304422537438016,397747367876048603838522182,1287211732179710479923571814734013226645302157484761927,1034939616672985752487188203836925731218169834485792539960178113447185078830440919907619152712,12947516120027830731247183877404795400671365172332289401673,591079548519491505724499787518042779716490400451659438970226964166680536516608599205054309975937598971042166124684112,43567457720965612307584063237170002,6037057321083417142375900045789437258472515029301900435481211729598665320652091455850921666667131168519988091,8067691131595388297711769646463582288927503233689319613360,405140058720791372295874391194565253046020262805174173229303987756127359603278273302044630876084948477770403909051341,33208122240259258194333734002511081671694859761094682300245157115792137705771707026237171070733925186737350001188419664556176904851517261003845846693465404356984955251468641279]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 855988514802901494861109005275911874557682744709136432845493365302143378424678024083477482965522242579492491717094666861186434512547727035082552774439201871505547039893398473581849564931889728528958633203847464053261481556904796930362898838449896871823763087619482072417796090926901507484897761368740360434145238219186546944827320731536322663274451246189572749380027015708342539930599869325789973017867439028730143429542806263345102698998402192178843398782544647393570935417604291767490742525758830201148699816008273793282036546661431289929568673789556972672604074716914101591490967773022382072913001902827803029046150143700425564076311028515348750069897517737501252648858234616484892633745261516576652559652785739064355001090889430007304803847025703120766156842942795187623229288953128923130086438221224600342410561187288613901356761422838168140900975140277684400825537021977845873660021038051913972556080708539686948740976020794635219742127254248601349944877962400697671709498332535090388349004435222080181991520343807345000322963987285351615914227890568029345501772406898623467787347181345136347141434051344072291942750198128265235039675030635789239697452732931988887207706060198203963301900935418635626662250473090066096351922097651073259926058162103624522251015406425332650990451590794502375258785051754068470950832719462836565931698384928002319945565743050878252297912306934934864445141976042580881106261969206753295441957251583200996390052093963065021635523326454023601143662926250609114173280367670612809847229856213360475733262206774940501312515550205763929154196488464751433622019572427755840168009608199278782316153243223597676497958690412454209285426845363504365324063179963401118935181348763517855577949665335280643223863462657515017930620832304234367679923492872050306943158201940417233050579503161522679337514691823916240857835157033472779274516728925643143141171767064897034337140276240310925859829396831583868824904666528496369119141500200330502294936739257184110213974722312670148743954466864318875581827604995108618459366979292164523786259341276400933435988552621453707107811043259034678781563373403736145524908982807021924982172827207545360209931500602047425506058156109918344551752517531139374882667635714639609906533418933608700708353305047636593746222081959974951932156602453453706958184395657084548484763832258711034512243880557983667074976547888452367211296324894950627222268800834128732299239401753364709340244080286733201122400174757336994654419478147123798377431247942174377139487847513028374412211775115621775629859764987831898793750098884350030047150183616413080748231826263766555074683144259806888424247944192658018763423894731256351776317517449013669942566082760558021911243917067228036969207141680241325813516679999406599947849228893702142602047822612264540494057949109955082443225807968219546761752997022583187840445950984477)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3723869934871985264079593448569,568963797081648111722702062992445899553743227321296625978217803448877315997748445738418107898159962367151,367550364733101961323340660517142537397,4287251065323056766639644388637139328380614263520941567295226702672478858504727476231903684909987597428179116132692763926,1340496007769631485000739367862828749017570294447984572251034061778296060113935450901879825689,8141520326752011293578315626977676570325626623421825033498,4660951425692861331232375300034116809144278004776235657705745912662381678347133358615162268032009581841458461,402582038136814802204468515,281811183622982011441178789212788630820,568963797081648111722702062992445899553743227321419291476386146393622811826765644426722840022910603732295,1069676919372557115727129191753,16054312505960861028048388376523828005883590009371255276909417862271014170905657917660211093972302,568963797081648111722702062992445899553743227321419291476386146393622811989222997708769459759477812208977,2384766726459776369005919728925376098328239102200433678036302363752044956448236576990251120481626649546259065364346214172002172904787,5376637732640971327893898996010802765215825240380402321608969643389569826074745171109092718104353359300011937039170774358,5376637732640971327893898996010802765215825240380402550776746046496424967066777126886617165643573098252162377076749477207,8478221253777267213504047140366522961165655066398325147803062340485306900411215920841849607136650,69453655358315974409209140688994137662617441353288295969968645207016422717705738388819583768786904461,60669120550656555583454268309265675487453592736662314524190094,69453588510943373377349689260814937405652044628024390329219129276352553002586582960997841456943179151,72151889094237849622254986502089558364170020535087521313663421576211618843215529162538777597726322553832888968592,568963797682402634609367730709946504322085686589806511509308399056856038007994526959101798964254977664401,4287430837427688348562033910807993816395906834657612806953003824643431018025110564275113587561371294033589483399251338643,190383647820963772916143141778747485720275878782357,8032705809558558070325701127546262,4660951425692861331232375300034116809144278004776235657705745912662381673694754243729542548908846850884347288,17200681789551288624370806341871006,8478221253777267213504047140366522961165655066395401519987752923692511828287177961043578572613073,69453588510943373013025154173882556097869046303884190853694215001551239702110840959192621068922758614,4660951425692861331233867512680714648899684792799383009420475377141755173864819579982079781216695156211820025,60127351070435823495403792425581242647849480616957863806194367395480988489308840073613598779299012973988088489467,33055391089095409217713316255686939891116887730476966772153908686421646415549848614646368685101764562554029533004575216346623]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 51580104022394770720244825848150814924978003937339813659804805984563985526987638935474815353704477538954887749670672600845869784945725928564485655231634530843770775406653824743554087424105972128927460189828123734682317338157106938356567059594913455161732325257004702162990002310198599310897929581761378802715518575052319972803335828665446642340127728795736784430839813120567156699106934228402966941069337907121322794715549639963342091474247274975717161920329734784425128058953220459211352658036884118581712155979134964125574496378823677881893170159521077396722516391974531674927839089526511411649815464869103108571701463623755811444288780224646115675263545779487500068781591118488643271516591987524475829405939306672876892512006663605407781406608982347417464194259071330921994683603757065423228006326713296799370870889644136227440833794092609044051565181226518989342016249852508779825989195430954519459022270580056797878571172326320036681206812486675319232057186634632711386284678898015652376301221816181991194861511000855397053792111648519828474808645003238594121170376230611483716216284598772265660499429324740647235678539046442119691276556148931725690865540855950817752117022931607488249472961822469397417389328470527401091086919662649947656823539412551768580736528823738235200092492287312532970033856937300937828954229214949711601174217604742632663833968406676792655253677902767676462246496119709242416316986636212311492160834451825674964063258561080042810574009653529111660111214805373764788168055931279923387315121150303944384518871064962672851930761367537355244543457541323307149632468409330971431470808690418492100946245519669966848525036834167664543079227772346520700299032197215728530721161764608768350299627112832549165921869058124678515625659683551157229846114168992442518717841016667335790643967512893929681359876143550037979792483262726008194355135721594947435449916703229773929852498382324210396055273682120274499441728216376140271541117442950140659291230365657130001797194999640251562288708567922940477044601264176548859982424707148330697668216513239007948239880091143205058216816001942099508038820177143561411319008937942622813953842520754508469436777969837245675150097212988310759894276795744724278934966807816611937589115313370789386453372901151631835715685038550900560218598489240652875764399791224130082023087568140883524213185697421390005036476843993110101493456073999633135502327389824802301475288258581768253628818965628661873154922339916483330112153159641364859773869249392579565801109520480834494759306628130772861643563772132184824789956208248036120705144301909200937848954703829069973990444900299127758593901065040649972493618338251994648397873697542263798144930083934421882585746311174269727049380967653536696865367367694191917858285942282431996638733719237629323739370690790826671708901090963169525365433793998689201972146726034770494260564522193681744587710397358086035436577934150874976568)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [32534797560062344927824392198825744,8018640125298371652715586240063017318006824534271479363901052840812953787810401545020949627023235974984476435,5560009608957448872792056075516577323695216625792121472381236084111435976563728366142274469801056412775851799,2562385144975188253885523998615278224274663747221566186957716822581970829564163366749764957669054090593123492364107753240,69453588510943373013032568487642645541445481553108025377979454238781106228574389377716158472942364443,7405826668992391340346961985551715038307922560545332504349,38944762041267400769707977877268254,492563259969010266074314492752925396997602204136234472331474308397914142799537528333440835252116657459451361937696543,40242836246231177039593453910533920,9780047062378746573620262999631091161456106857040872008243057028949249902020798702069594950240651512524154658,69453588510943373013025154173882556097869046303884190853917222453536383476172916095299368119995311907,4660951425692861331232375300034116809144278004776235118201464648239445894999176737287152204802476543540569892,4660951425692861331232375300034116809144264518216061960013560245942427736836316121699106696505446270914111269,568963797081648111722702062992445899553744873629911513452327227568293064457357759872493346785509255522086,70273907754918976570609217346098216316245657250945419799477732197625398471590844783587763219790407463,568963797682410783748648042308449510817198618611151217173786266961198569771189327924271935443098415507240,568963797682467820755985407918865027296474081199660658288808913176216381703771250600665308870871550633769,4660951425692861331232375300034116809144264518217066835774557138267430992694713218101903894025603791838095146,4660951425692861331232375300034116809144264518217066835774555311256558077809556790907613223705352829300483883,69453588510943375320285368269398179172435412494299954672068462580505220514579716089981108636484740908,69453588510943375320018574249096557466977138492122141551355475752377119854778300250837837995596425005,625545331550389954319671926292982033500805492501849049789735240834527980020946506832361551095100569329169234632222510,69453588510943373377349682023367486547515231668603234908948636700237598602965890511933552790387926831,4660951425692861331232375300034116809144278004776235118201464648239456786694023265711738384589915253588993840,8478221253777267480298067442015193306838790305492422216226702051642109989816420157570206555809585,568963797682467820755985630241485614337902360009445171610352740014794283244054840172343128814204101961522,69453588576129521452058211932730862262737072265269214676697375249218804103197446086716737862252996403,8478221261734560724124580091697660786208358460367542395067380401015588449534293050327207671605044,69453588551689068443634069315779976979546202711383458258962099066790200352742252218521560211666347829,4660951425692861331232375300034116809144264518217066835774555311256558077809800377899309877006785184708798262,4660951425692861331232375300034116809144264518216062229753731910807225472372643774800324550663694861528573751,4660951425692861331232375300034116809144264518217066835774554214951907783161282952180540825426937410148738872,620619780107341599813061336035800611823938200328417170497819468968737373628614683790155747671231032980365307675780921,568963797081648111722702062992445899553744873629911513452327227568291735229361974955882537171310142924602,4660951425692861331232375300034116809144278004776235657705745912662381673694835373367957155590542639889491771,4660951425692861331232375300034116809144264521511892967743436494844899800758639538507647963392852951807665980,568963797081648111722702062992445899553743227723619723093750886720108146347479624967057640924490437338941,312791155337428336848532426406948740304976404154166668290465484228206584273331551632912335619439589614686286976755518,9321347339181199526631240429358241585044926604659321624348423060869389734361121365790653211604138610005223231,4660951425692861331232375300034116809144264518217066835774557138133604738113511913749754400821484625233815360,536890516939989891651416689360115198232863134356115190179076037641238802803910744705767456113309023873260474280814401,79967838809709166604512267734783381224896383689748695439911414061576177414152607037509624433408700982221527426882,80569065710899267910851974767561451503904558422269223920422920778550413928069873894285640248084387451440390580035,79967838809709166604512267734783381224896383689748694033521854289838168417640534132758933304497886663464215226180,4660951425692861331232375300034116809144278004776637441256667967939710637667200550967919125753531192444036933,78915691732626489318417780427421758236632077907837766731444987934591738774389189550087196153221510284505908356934,82372746414473946398241372757760245716011405200209815672707996746689540771102182059692571740995300625325431564103,9853439018090428861991809268280757943561596936694257004202659871809587874589107499184673824858415118290102088,9633263150955381996877170462331757597245126697734102016323851343228443278484612957609952043759843052380858185,9780047062378746573620262999631091161456106857040872008243057028949206342554275985326433231158891096320354122,9486479239532017420134077925032424033034146538427332024404645657507680214414949929893470856360795008441362251,9559871195243699708505624193682090815139636618080717020364248500368061746449781443751711450060319030411110220,568963797081648111722702062992445899553743227321419291476020994002633766250142923007987000714850063198029,4660951425692861331232375300034116809144264518216062205248770130023922479169770911809464749163561074982758222,689573290951016261588486247115889700829443931478907299681886067256933580710009261155475801181223469050764911607654223,610769278558242982470815523531455655150814571056384425682297169592738975041820608342141287488084673291625825992550224,75759250501384472633430338871375566664392285516903466885884633052855651126687617182207667987786669199688839833425,2107400926287998789030187819113801326179917236435467674706453986648695042139992430496672620467794670679554628064692653860391124838226,2107400926287998789030187819113801326179917236435467674706453103144277874825226261180874718912522685874481668311902089943344809617235,1191613656427102783389572318416586238516813273575137430771703412258010743476027605262150635899269620541268,38182514079275920025455618457879484900509814933230920710687480464367676370415933287067666787047361372725060937557,5406898473399802287928929298807713060618126480140119919464499622100615377516459158672386544743988964002445913281806837590,620619780107341603640916986545874557717941362399883739030222200945549360150295028136343228940527286496485305640658775,625545331550389955686703629282364486196564106643026887534369926643364861525446533402066794468270977936582645144201048,69453588510943373013025154173882556097869046303935074494565701462970866777458724236048080657809778521,625545331550389954319671926292981972792402610447815583556550652599562147445732786453001511975962764988410321969456986,568963797081648111722702062992445899553744873629911513452327227568291734499195229225160307716347928880987,568963797081648111722702062992445899553743227321296625978217803459764357897224799195436739625386124617564,568963797081648111722702062992445899553744873629911513452327227568291735229381788043058698756710645999453,69453588510943373013025154173882556097869046303935074494565701462970704537994981460940467341470312286,4660951425692861331232375300034116809144264518217066835774554945881148743754599244201489171730790855037003615,8478221261734560724124580091697660786208358460367542395067380401015588449534293050327207671605088,1193853401169280587600129760697154682794934919072372071318732547479151164862582517740043119037951378564961,568963797081648111722702062992445899553744873629960625153401851555140458212722666999181266015533079308130,568963797081648111722702062992445899553744873629911579309783436604294638470079335957836944636079528585059,568963797081648111722702062992445899553743227321639970830251392610790796183951454576712570025901503391588,568963797081648111722702062992445899553743227321639970830251392610788136997773325927068371371418225583973,568963797081648111722702062992445899553743227321639970830251392610790795453764895758814178985538786273126,4660951425692861331232375300034116809144278004776235461546316681828607809808915543766247627442574294119458663,568963797081648111722702062992445899553743227321836130259482226384659999989438705214593599772210057291624,5084119701715686570274836457424559090496409415046859335941636743162860066114682281819529514270276578010125884319672149865,568963797081648111722702062992445899553743227321836130259482226384661993831402665981650416662339613992810,4660951425692861331232375300034116809144278004776637441256667967939710637667200580684526616198158792140105579,9780047062378746573620262999631091161456106857040872008243057028949206342554275985326433231285000683321927532,568963797081648111722702062992445899553743227321836130259482226384658005417248565502571569979057726662509,8478221253777267213504047140366522961165655072385365980588458533787876574979993458952254615824238,8478221253777267213504047140366522961165655066398324523262414729366461844671154239200875606288239,4660951425692861331232375300034116809144264518218874641074345579011892490515166760108378303794943052088452976,100622011561272325788348606494550949329206959476154167477105435647781368037459384775784498558148913009,69453588510943373013025154173882556097869046303869219961627614407111396552890558230915742234235217778,9101171472046419716934094449686663648210831203706747710745800426946045780046672887986190340591783896965818227,1184894422200569370757899991574880905682448337083433473179132591075295997377861873958519609064864950101876,8478221257755974832846286954454602801033791739563893188688598661491876634389017074226940667340661,69453588510943373013025154173882556097869046303935074494565701462970217740351407382594514345768626038,69453588510943373013025154173882556097869046303869217038356665455415084685935272906432203810427479927,568963797081648111722702062992445899553743227723619723093750886720108145860592849710150747591701998708600,74556796699002082770026141793591504172712457194763651473940853235143135696615910018561142164475527184123106011001,69453588510943373013025154173882556097869046352980918112980652308790284902236107153642676955339925370,568963797081648111722702062992445899553743227321419291476386101792132414765519361355286294726187591772027,230174237153116894563998262073344110148849561973093360145664007267136165539628001515764330014364749499806733905343817290055001980,568963797081648111722702062992445899553743227321419291476020726382799689035968440147107223971276829861757,69453588510943373013025154173882556097869247269276307794473538521519581453478633158270118026360760190,568963797081648111722702062992445899553743227723619747038993712749621557060728041616878288068188741674879,78915691732626489318417780427421758236632077907837766731616654373566897609727912747446867408315427364339103934336,171958756179495750593039165057711568225058652280851909292603047528472850351355822371415710058048473340612447717188202355467855745,5406898473399802287928929298807713060618126480140119919467790229480752711163906718925331122756378611078213138010528130946,5648984399470780252180428871556243907033323423261637963566890832649216831631278213883303076417325918088465063452409440131,463011755321714406664304176795145341694587446242902260534493193159278172098724834198089257378674248623080809621989252,9761699073450826001527376432468674465929734337127928082317347508788337192687361383180113374858031750579332997,2562385144524212935463177637125724080578366701019031465987834951943350792225494926587646965591082868423016186560978724742,76360514105272210953628029806998254481239519287197532749978046701302347525629690838773587254681591227656267999111,2562385144524212935463177637125724080578366701019031519907728286244642354180938115383614318600969198381545179613331826568,69453588510943373013025154173882556097869046352980926152220912200881537697423046027150633906779301769,27436385089939841069439948460997123876959372709718691178107139932615927535454000776237737204098159317995762520077688983627658,74556833401701907201503267245123640204805002965384826491448422504506183351204435705502308173468909238042962798476,76360477402574574240143222830531646922975232432463291322963185222076602848035757447718417970417253360405246486413,312791155337428336848532426406948740304976403933027702461951839964100005183286475241510497376587220754681549511829390,38182514079275920025455618457879484900509814933262185899878382903557112364142394472132940173891443705600939239311,69453588510943373013025154173882556097869046303935074494565701462970704518181894284778881940967237520,568963797081648111722702062992445899553743227321296655914156465411195452040936124160688092267473583318929,41650803200400475261606667940091980740882109480160407872219167122350272549306053095935556912718202796032889594727582511769490,38182514079275920025455618457879484900509814933249021461685302192299225373345438291803316768747525692288869181331,568963797081648111722702062992445899553744873629911543391919197560024520371802333464776632595864164083604,312791155337428336848532426406948740304976403932987224690123452703744974428039202065931913174746471593344375896254357,5376637732640971327893898996010802765215825240380402321608969643389569826074745165651282161703867127461862089420953462678,104211139471800262769066187283498861562721267650621856102539292594087107685335550367987499597180003176304842498868070233522352896521130846103,655096535529137492824164497283345458994351175186421313043352569487353608514360044681804932414832435786601159083534232,4660951425692861331232375300034116809144264518217066835771562155992529149492523070675388614502277149062440857,45397291991281622432986998735946737303180781374454520509876389184153464176917016206951520656802198619920231671706,4660951425692861331232375300034116809144264518217066835771562155903304387303847648585294403177290419172124571,620619780107341603640916986545872615041636633708230249995653341089445930892286489634710580395779145690943536492554140,9633263150955381996877170462331757597245126697734102016323851343228443278484612957609952043885952639382431645,568963797081648111722702062992445899553744873629911513452327227568291069966326975181830537508606793852830,568963797081648111722702062992445899553743227321419291475290020165624634638112880802185627758169459632031,5497680695676607088336768943016934549533461786730028494619520998120888789484477763386662762985907286161759453527203227552,568963797081648124653713323331159072008532167067576437736169623970572641388308908293375762035694878435233,84326733843337401075617744198789638378547892825351403593919321450513542274791800557770685049615824274333087410082,4660951425692861331232375300034116809144264518217066835774555311256558076480328795122697350801545768751703971,568963797081648111722702062992445899553744873629960625153401851555140458699530214094311800817866806241188,91052789640346648619218909250911355855786843215996357951505704014452244949521606640964693115829069733,656327848222774820299548217286474946925759917038623358249114507628958125862643691580664869292369002247804263849895847,2562385144524213009386238497127341016990678515953712482879003590400761499247638084065874409219537495420740147949439395752,591068576128544786375659087868176146316057807506556610162821009530799092850771765847111151761084717181244184176207785,40891873363220322493805533695616938,40290121040363933247403,493794873331195913633094482818536640517130149965163272968972208826045258497233360664791678637288028087993282332829637,5376818736058296547150600595791744182516587338412928219934386845404425706368011438186454548564378005706958627716655589355,80120842696104892300823321353812056765191258042589086596831351281193487689812344567507654086865740002434870257646,493794873331195911445843758035524716144627922847541907615802777932832822071462754254838679437912104864480105309775868,2308742107608379206514505548879554803935229,360834099329478385747720969112372643545379003790856920730120473802606487017202680922161110628968042382300201810187960806614870015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2342095497473932480596763703509283518604390572375596340978596980834813370221481943715706092941226710602787137178501356919195535806994380009133791635772930549135188246898848087663893877736733608364839475404154448798630261213814288780348574977841918193530145714311043402149907720397183407345214605973551993380967234850392386153778013416886411935645214856388475481619631057072633228662437376896424981224864059526609692992938888786746759147116739191983706407749086438543777124965774587294935154005146167658014787929815177786142325889909174407974131630884245487033931264729998486393785832759028506875806615376446227319553140527902149099243075061507098940016415915537061593314178070054593723618004543107853458601147477239880334766847547958038245659306978941511767178033440117631189819293740342382939976312092444277687907992769737226877893217531452157958972130326937932951364082492778923608515721389778389574297588980676458930881883089633837280235449391517069346928580304812189355654923102432632296899928965408118450868470912500235397756383454799861081911204562903210166674776636995492514267814392322371703615681915061137308957183336251145813961525398739747448275883162781643686523474958607784266852818430283281419669515827987942695992005657058724075486866285683890764401021814758027743479733405034108555018132601091991433648423907915489340139186708197355577099581095457553445229703580580459974303918176663052510342162767979124253385391703864708270935112356247349903484299114480589033807397243536275782223867939868712506305802677165309959025303745613025731146648324575822752998295906133240040670290902622832260071111435245712423044362132380000162414829738065841093779470944786035143297501702356697969800658828264621453780792886139361883966607991546756016017110834085160738688960871137259878383458980557801923998220385366879826559082954896924981171780211568884164622332827098657110843533255741392414984439356471717887274276257912306751906153357021531216052871640752505256629525683602364745135087453116272865939165076987331974438757508428070448639139462509778409798453191174702347376682903632878779416247909667201270760946705168752556633466680493237523799796499364664340556757572838736279339753831008894180063835148256291556495713525509877465773214855734154599116424252032225042812689757780974218687178963301895493633877881519921562409041136826503834733511707056167715029700711578420476695842273652052778408665810601689986701280561289200992749218963166175263308429832700903944856408239966012864826052745526101746430576990477795985586840342344362050705511421746283913777212957887383832245858360366149257682290652974081481529011853080537507466319714612029806756460634382187330336495458345373422610180536080824168108160368661364420458297519521995645294948508670109774634135645599951698475351129471472719929328011081870750579676854524078285440642424883831882876188916589209778072423423390039492462461823662016514847399790138183746182932673461668176636768860920616392842268311064939377043942441833975849930703289340303321379983211625316972371422463099445536305305655021951170860341815255814846219922549736808204845682570739786625645363766343651973421167446328115531621438162971210552207287058884704025013191744484026014970729274515596934490510589026713059773135887526596942469784967531998549867201643224849475674810487739978565813291275321766730282325295056140503288603594463624701360303722339582391803039746590293407541356921908)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [493794572662658792820822627107921596612816473726426680074636665176442141610570507320410266898195266862449680791480352,691536856150839454595000613778610811873348,4660951425692861331232375300034116810579881686474981726900917434105697734137627428547847771837660995642304615,38182514079275920025455618457879484912270390762116494352145264943685751706358104463922912827591127474116654901364,568963797081648111722702062992445899728989463480062677648003119628202659535204524725657491286778599024855,898207642114713798592381488083261059844402205990628473148817421182053215434432182701247895704269316270357,33138012998280453268482757153404145450465222006707394688770260118791714462370037270180174629116412284496694445145387190823237,2562385146478237154380876125695042250980808949187034847928557449914797006130967775676791395495323658089065228837561936244,536890516940003330119869752110311458047884443801183349739354729836636822911103008453400243844583085737104656172165521,225985959668106341922514903530226723246,74556833401701907201482895889620893408605987500335606274601838327001411683509990473867766234359013030424750434741,568963797081648111722702062992445899728989463480062662682226576367208762435703253068102096493644418754999,7358117004203735438068791457371494676907177533396277133312952579395242161903526798946924734686147044511427043,45947434996061530036244474403068175633873026353878494398274173464034273798957271409274242737591496614061320583360894036191743]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 103374110702998366083021188715705391285559364596416352713733718621458615092029506092300797874834379871927357994771798131123105817337059316669847143704924925587321188355823548569000179108091330384900858535008887749303098951829403390309125364169557466701885653150572607217830350124700026904951954693212446780027775453964973948163095117126615479558585651675210990704037318803960160518839449237033061330056691213871310619969221557973162516421607861612347951503785738513436551939640680889786450005156732938568808375730344459270825533416426939776622122456960427125443174874883994266412712135129659979434197527137122906411457170919925096801671106545759748848505229850459085395777976100147464643823431317108391697245454643670043498760867563240227133500738536868499135170772473419319192237883326044813761795941433396020648172168146477380759591654695225428917239568102888965379800682502165779935934645902988567148045588952292467558598813011984880673449986484174370218810299926471001286577032117764863603790492647499780258187300865992445124394476315012126865118209009083846403208446279161298889087556660139759007209643621447046684629121722478413957384485817803970924086922733410625173506424594923919580201480628133022201357161958789618684529616558759884673383597768089856905473264533419322658581203011405189495948342219111649542931863069579221291115646485787892286201291267374927134926493023654815580151232091046905742108084741016128619502193110006213221399049369642303142448523426237810542275877049546312547449538700081314076643019497563416304749272287157727981593183373550995158793498599396186481825754480669693458379784222303879351713432378476373869178510793000250113417830215889482246101377209233611364287929845188960627769753768375558689246463415161979044389098465357468883987434479870741977556597382373383591681345730346735609443243289323935659779068638943154336710352353246142106613039977296132964644678474553015983465086598484951874675514092793518247893355752398767381672060504461384254059714605742258375916540752099818478301967294130661746086408673149740479473846996294305835250356480381709129521140165262800314077884027876777749675070377153129736276598069604618686706591182193321743318180684528457429559916154511310076185048627242991365457491313047709075159114820524638328227044919718230350029277257817562581015070257624815415431944188446747755570357385368480254971048373029450345009035155611837171120579733779111411512103661602201616472935142714990521931943962065979396977690889227643415404883050866147145863118579161830303858108150029046159197274478461441395941813983965098120164729692539711122367459300042292417086029310153166489445456136526225231230787776370400609905056920685913119536699465290313601888124783073400766550506265488949871261788771594485381629767661661638187171576421231219088840)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6110449276794632155042949567147752056181602874371622210286862321543985598460284808162437714896319506966227477,2308641085631177171886985717294269946145311,2562385144524212935463177637125724080578366701020688154751674396941409032484441398849127475878571483934916155573916510759,4045167602329156904324607323649218242928141247653790314097956712870879221672399560561909715090339939425472072088159365717,13384328711059844967820456320973047469005881742872271034109089009443479630366954265980761907768086,379117914359483483997692087672024494477820881279627359855344390712119874284149714205519190005231997996421850865519198846859717399,13384328711059844967820456320973039240879978439769124249799617277516673307125739483685774621256563,109644420801002249976385178181411137461288783378588668777361739399222424218577932344779743608526973921,109644420801002249976385178181411137461288783378588671700365014061028260625947597777345782920392059899,7358112523893698312692375921653450908156490600320138661107144741577220310226945626166473050661577667435932671]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 60403089517941308770538386842887756286114401929932633496832811523521723215933053116693077494395984316030941713139388054341009576352878074823085258810190264868836387840002878600836821246937012952106134407093495722765060444187296446045669161220879280197872608936476212252997946498156981168687648522897428463519268752247034886737926553999455909507408059673445131253668211344965096514181753953244410325368300174776587854168666379230941607432545967156938169867971211209372730582208031117669231815890878977465183278385697076957212085643883379936020584898746024851246232823955611462604730802476880516014167763681717858006134729335371232255602920060787986798922574938175196164133109151680708416114861431101589566687984308410416667447472538281580301236866232111639187699438869945443760647678429991550748028739640010380076633798158476620341734144794769636795316570807402264944612026422930263968888048594881073722291498835357213360554934224896520734700109056973370559663152574898711700836068889414151182976097462022412661534046177042211834647102646392243706570120295335125633979180236524219005543477689587330975544689550358721553113625153928809882348217248999678616537922927359389111608312294828893933106189472441899571596925356534751721687056059883574792512312474114852396834023033501135236395317934252961139144264445304606067907754261418579913961263217925075982307744077504178643790383338017248735254977334553573151826841687445074285810652668604194279306699298636702554725420878481032417250943630901268101815450972096324761301938223285136557865263023965300997640590823495396358960212677599454734924247906491392004236116165206828009016144773877931621903332717319116275632457554303823498954649931117067624139995771100653718900440699493656245282863346859063232368381580793871132892302771975170057983980171338544073660399403897333325387414761353468624094914648383577413519576262155900811067012704161986554732049167155187382783837156268624688158114131754223565145051011807346023205193803692589980419945374332983891016484904563753584712842891718725403189887410044317282176168991235498679896442889244251512853163440488751928425593101697167762914986288035421096377971070931772043975939126433869175631950387296953842505477328545835602184862339948284003476591845416549361635143880081780001727643628060842375806899254321255007024026044261576578808508315204302983233662935102011020832995186991285825761594317552443134573624668814101919906364853360818055681217895044350527546199260807187169376793845212420009151620023646453163507197015225478406221640112491566348712782676634825750482566001355312988864063694460671189513535574833101493339705529575147412800600046617590769827736547709093301071918007531024351912613535778539364633282084154566044651100236883992578675523070286839317172977722447574479146072915880258891627231063082858996867626848672)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1633829188361797481423395546993779204208981743135879392342638286485326967279855936592289049722,4660951425692861331232375300034116809144264518217066835774555311345782838669004217212791562126532498642021500,330047522103732358644608126,181456335160226935149870912427614383237,16588386673801737564695647776927624458032024898566295640225226979632441407651763980060129831464076,4660951425692861331232375300034116809144264518216062205233803987882244699232407632416325959067722351479205012,671103600546440668510304763563832430352045728569311320838707285478575391109284405333249033132617618958207746194910358,3022525432914158527805137912377279262828605040325294970180720881294353925691333343220689822137711027657403694350232576925206319312130,74648409204474059186425142547529195615638072484297264678803062644135288809377217264214700027262643612,74648409204474059186425142547529195615638072484297272352177275025743283087836374826698817174040063487]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4180198790697451170384453558409566430612354305499950355916308736429048692776145740618349563077310314048584556766526245277588567764894523995833461034176765554144529210261006780898144396502652335455610986298767417021867892430612082436367531514883164178623744442057432309108757787826082426496319346368074242298049944003913179079879686504928272560161790368164718411311457398603694431286647917418047008345123938069154114875848599351044307407884549313308627474876547963408914197416096476376112356439751876194892817075169271134749540322143027062493256769272582803032755897044971786120157648366632730249377971306182249215297906400191467583206879171425172705194245598307905591867869994413171462073464170493100970789213407359956935930342936661858340949698783629778649012795351850509269557230011291228312526390459693808092549687334155449124518855906042909053595214382080171109307236465875066287359550161998165589643635611899160560576542597254260226042154507727233859771892453620431656938722014232750223371227743211494932199727540374622286290271605086924022498208319583179266908082499370029617153301345659443691917197474385053434169016759117738798162076546963816648016189281076320095835296965062260466626597383433151797831653835431505161616413810391155288693146469366452793978750296235062183021825067420632802674892014995744598028508653944566204741429075279307437458592736264077230617166087749628814509617111840068503624817284956805127992119164321133059080435066376933860375480476002096493085028543523891993805433170540864316872346395890597818425765325901786334760913421889051921359969402137465185770964422073685734086230979703019154278546856421373763230442797206000562325458419724367160468669265090812849116621395395221668422134619842548150852351898814786829564794285360251327286464274818660506101845735264514956967826091985322475719816210983599155925683357071135054744767803890932904560892656577275832016677020184410410968552046969016631278498485755508944827843424386416909928018637780439703768116938162692768401283728297682481510527355117545212766140578418941943196107239706585208157471856095052594956978483992405630646084924429536474682784111409245374233785831561200909822518654786523483323252875678357793637248005223960323972769153687148836140949423970349643809339585314426007678766296182122430533347749074948415751424421988593457988529061406224000576762326803739096134444609655314855196549348449710148154675634933345947103994002086076507927029944040289768423334305346523753907024347944384744729171367281053559854555321361194403346006293757099001603656406782913371928780470454357462426513200707308464412944888619885691820183204981980464444977281538399080448756765414756470886366431686061270901626668753860765477419596592230885751180142250125921466846459670786016154860057353539624773477508507298627556321116748864086453634689138339820)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [568963797081648111722702062992445899553743227321419291475289975564134237576866597730749082461446447672835,1112347978420169043338673450760978394979805834357399712179786331450605354540441739809339322330,45397291991281622432986998735946737303180781374454520308911047950853556339858467492275500747879976582551680692187,812930679562905320652011979521542531252459654944401091852114341858,8478221253777267213504047140366522961165655066390285283002522638600444488218592583756970209685476,1536647887533400355976249851387543351565690018515965659411492820575836504938693137469079363938037451868624539444883298031416975399324539368353766,4660951425692861424941003686721938600283221382161317628464675755465217718826468409054732059190250151799271422,568963797081648123161743665980275172680363260980187043726766268268539359807540205375507616317440595701759]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 19693421036439959526906851750082336876493614169488209497298015409706686382016998918718569980011006972867006802839501257122274633820470148646761741180483395835785502637594911258157645965836302590379906904648679804817579463277653959890955919465279660796779770377077108974906862093701499101935206565471640506437806362556320534987772001390435439229673682367297323280206672902312697490955635740031442874084241283597200124643590461973794350572335758058041947415759547740641370414612112603918863376091118897729651649239032777105158292805452241569741917504382542749401829894173310925338016826523535688039993202926113454891364626350001997288192200887612461736308469706552008191876801389681192037686645232907440833201266751714281725737682985245297378166578945647043833157508987156265621218933436737596900216449689912242869554344110055360437538782185766102087512129483244515295959067266701906641910395882337395706085681160343100159166140815822178529369650804981022712796932419165477865193039712413936268629540935128118970448705552458681264652137098637507029932933908979751149473378315395905055169754940944036459877228455519214802543185462296295177282675832376663800619983179617521133317336077768892627583904700475132828768014834232396069859914953194921177284032103950222660507644228500912784889863713356032363461752826876163978476061662304325506989330283804711980649876522641491549271691487899049078470026424845887373592359266562264923710605377067769202472065672954940069719609066391019453635278400250885306096933374922491153983592627879842005449280894884575696079759796395265562394514980925171260833328231978946239668932305366263100721945858575034049415787004716125860027292145081451532770271946597373023420648854479485996160239795770551159360176843207155072359561051002875003370078563709814632814508535221944360533482109165820254639413654172066969990923804518281469991142139348822633804267350875884419645780524732582349626712221583404733413474651571263140347652692292356523122571800959277644912339415927749002554630570615867183698829798465677931893396729202060167985552525028523582637596994711199223262100029317927144361863290705671348916701910274670906000560472151026784891295444378882773925569137151559864155091480500725217886403437638260639762223950424556403435572547546230142814229438752314168776223208502429947462975918632707768254299408311826651371449930505837462818720336804474278007007059128167341026335819049719066232976871391517496772005326233223287391314881513017506800862427742421670309741131873051869598689896974292894889976892458593129350876916456213211331354733665320458548566316868088512041812149079174535214745173964443713792947678139891558737326374272239007426068362141658289609905436088105862121482191410663105332042808396240486455440424028736305728210964302954779130332144)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20991059112562293582182594442213058829279426212672064754638658876621355218686773854334525302993840673124279107344848235114575,17082262887934225763726223990350391741896064605973334720959868840816521575878830878357113847249786204647725323286748435114520547875205209,591068576128544780360652804374825086306901233607789853391136887521035272667217779615443354120012941712775100229595350,171958756340888836912566404565252125999675644798828813854316021789239556069658484060848279293475838613661321722073754841169113303,2373976629551431589141508342992676754960600,1329276535265228514867773645403570458465199226638169541594832007811189755839289542409909527180882574476442146097298053912915245208134343324709118,8478221253777267383959049196568118714427730778263716436346637679344263670341360237013142306140480,38182514079275920859866298566367207686204333300743534013253804890779923773590960488049180378535537470128015913281,4660951425692861433089147592059887468817056897233846028849986339878362773390035814983123678436976088984957250,38182514079275920859866298566367207686204333300746825825837469432359371482937121359640447111368301521251130782019,312791155337428343684024717855680165365385898399758440378078416195096780158071057134114615700808987660812131955224900,4660951425692861331232375300034116810579881684828673111956566796033935255441820005168081231682891449911849285,4660951425692861433089147713506344149953331438641730632228026050077789909223018258459967569219194609591234887,568963797081648124156390086921372982033332138967688058909884531828667743516010682849489976013725685100872,38182514079275920859964079774615364343532297875840210986798623116061873680545396233731513468815205638901353001289,568963797081648111722702062992445899728989463480062677648002673547956496834069320196288374895177401217354,312791155337428343684024705631474468000148112528011973992980871481623836220660150656002850593172580373847728963301707,4660951425692861331233867512680710125439780340693734567516007860879897604216431671489510793701811329588900172,4660951425692861433101083956847402085797328342462731038270163658298636017476469706858505831873566711906152781,69453588510943373013025154173882556119261409116218583463841466130549198046761242990857454274169909582,568963797415404255117432644206312561866412395194158728173671053276651304811630198034060079661026136666447,1034939117892732814148443254439272822726687924805560461637995632448031821970830567636524446032,568963797081648111722823509453649943700878660921678878791592364647945965404155674953495698392834700849489,312791155429172772461854220330042999207170335251671333909756514440108532780924422536689644267858040253977212718526802,38182514079275920859866298566367207686204333300751761536089462752382392270610404919540624851263751525163503563091,291097155236826205443333400586880099246745969092086108746348834461461481305320660416881044611320436053141939572551116651503923540,38182514079275920826491501130224434105463255416388982120640844842620655822395690762507066055211949368512058863957,4660951425692861433089147774214747032007364904875116087718524256437446374863920942904420648934176370553106774,523346077309943452958940912446871601516420577277260610438836865718556256348031949031586425404101154172738231987188055,312791155337428336848532426406948740393908347412070050663641471981401074473472778718558129492965972451928256811217240,568963797081648111722702062992445899553743227321419291476386012567371555318093056176947873546518787109210,30173958775669395187558697586395911565881229264253846444315061998432799531605399744859,408833996801671997747420496657447872712602804856494136098052218287334021290953936972239483222348544449882352508842333,612000591251862388160339249863546933496922759308369338921190626229102326633426637283726306920437831481362996581740938,16588309264942120836073460944160406407977705919963974027825632857825316876043901920388841690935703,9119519460973605978295245654080665478707859046997880349833638759649260695956961301525177330790194311751381401,1113222590450969269086954765948543985911287759157120182438877477785295515564875184602759268942685770199456,9119519460974340231988976483065042225477241796592871397915280283991572387579837606590273972116625574867349984,9119519460974340231988976483065042225477241796592871397915280284616096698978239019846166949631438954571084257,505897127056761867962597393762424264738454149079930168449142097163872422275102202747760224673907903314144035857806499173238566443868866802878348676123019137913777664511]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1558369139841843401498660558056614041755171358876354401023635287920163672122368488500920987838399695396653896151802901219506255175789853846206624462353571477230468339740299026383711620960415034467062615074392485208479586642794472253974720358235279457908407822326889106946109177415051595542626845773675658673213383152574559982192777581796030650162689843725427044771606390992934806021667592660454423186414366123388048652448012723315101943376392948117340539336750734677569167998000148097519206820292598972207873313289827559313066706894134203306532634377701900786279887958696442037963408161240192849126883986748998701956664239151823453360060225316023741615279558056892544558766982502381639994129223666729764874579888614134430709132858632942679037333161604549241891919310017967237641443243090269192468284338662555296918046923993209982119621650457041975711480828929775277219945219036406277855487047675329222107967054121955117614887847212794403027581798279000193411084373252027234242851630771183878776532369626082790779737757908095880975228388817013197984229116489882788770498840374141572495643099569573770882150291360906082772255894889405743419356103777618929224623435530390462161891421358195080541643477889998917242149248004521552773080913718815014654305417562093999524923070381961290218081640546525529992441670428178161857489845208558246171158636402669111505186917521249496472759022692117333757510037680042162715770493365915573212688700580486664447187493553993367755087507908298632228536189363251442766179100161600986704312164084172808137671962016700062551139652808047927894555547134989894456843010750042610695792100095266880355655656668125932666048856661625899353492207686725858154517727255003477498802820717705966785885129040080473372710499029371534588075031049524253822483022630043881590133008525394541821012398097307373315952942022745134398845203645277285607961075789738272876890294748191461403653980655085029542392517275292124693300952819152620182108661759158919516929670954791777736580692194799789166722427809019106520364131263770645606773261448107664658238210463421043973755980372386292743532500737231322212511942432489903197247946495535286656137010551462972998515783679845528770592617710713165599718896794574447604790674926619117163288721056581930577481825249425148035547505699137881263504395398552762915572302302298875236432299079358088288560127003914385508250188041213347560728862763167151173568939016739812503797533492761558657211892592009204514044368351873741863425238371634170747073363473298506409720674579521991097070849781688404371048460100157814853587256089040573533025005435235102848705459052291309276705874683052729172582683742511275282594060750150582795393587796059870667737102728085540897009866102026325687027607144105683670247469638005759546267642561163624081235441591651448997461981428686001850993594845675542616000395411774400573979970051106583132500893160096924554796065938225170396162029250683211913538028827504730088154638865236)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [312791155337428343684024717855680165365385898399758437086265709918937847454045403114906784405049431595755025247351534,38182514079275920859866298069043971271894231213937713010070433370094103308953449531565707822939994786464224359227,568963797081648111722702062992445899553743227723619747038993712749621556979598403202271606372399736533849,2024940095818018809986937119168379811130863674719739152464777252761368176834416584179501347674,312791155392479034898135253737216580111653289455757591181361916819088235986049487532404479591094534594309847985009499,69453588510943373013025154173882556097869046303884190854006425434330505968739058968389961563334882142,8478221264719350075083031507089307348005390564167395273120530796393402473425427145176574547047269,22717804179437491446963884199129959,5084119701715686570274836624306699389137551763133212026271420378864638775619052962664551600822593758105633290528674132840,138078680223183891609491283650402965404740353961148932330049987105742514104400161822703669075193410413,225985959915699185187577387857860146031,43962784309696056043237831161816399872669489783825722543579490692098919905342848136973373947508544372885655157391710518096753,3149774629902527438719471227544310794493844670500442768602670418842238480091493235,951960969014134770864459659857354931656106317684589177366221096155745815237046353622602666742092916700120,63885055905577609013953096058113687968811462870603541965676159608607488082260275945935201353619712765045839606773,1311048676173586806405517849410107439010982730413482581230300484597901098591594131392634524705471372555927066880742812492868587372912917222634495]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 81800951474026048799494950416367868727573730124876540978188274207291651705377335811481641931205737257517288536449302295494471580212372537914596635243092972688137576060121084340660181199226086825714092317337003495317955346900683298026551834894532219391721464224580593624564266156649995195284234547671120709864123175493079702415910144687251193344337849465762514997307270731965709797913120303154424763015234314710824583540972044013183398963797815465374408346972432118043999824694823498130276994776902269894978044679912318953438744137776918221284624128577136625836071534015082299108000235836622151487964045599669372653863038123922732927667090210007989285297786514239101119876974377879728263668018591845751049050176176636122932086065142109525991846292270128517288690559710296263474462772818964716285310087440039370331063135082467378406753315206910116720680649622797682150734640568899802049678574318251704393958961346221535864818957986261899080906410577919827006302126954705569487806066085229077192863782260775670641824234618178968329129659958163273728875497809546852233563697284107044410431403501248453513017825882996814990776358998125789569319026727868329004273865856211919135555414848146996847209634885114647069887561125831511569076796765749762293269841191792214520912567223778804506940571761939312072052695240889182697387889784493520049175551899281248311851338277690168741701649438901392529665439336097888356501294486077935948672222366872399064932382384551683796094069083856526565794048991307092647003704750111015574303615855148804457542330868154564942246078169523699310276985978527051363399697121447425530104649686699491392428848551948526268618097210574034411191873144410631954631124901110516667931427085050440692862973013496820807830488098041331665733128409792026513981126848144107359340022733377013975122906271108982923611521221862328437680042682537790370515019117827841083101101624349444113815695800846463776426258271850405111438836758391010086811919984474902788706456572171420901987960206493517223226022861654239699261455474227135954523808410893031787177396110191690508245760184254555158868656968982494158364843991539404423078967432085021739693869023181798489292186169920533253183823807374773244170809085944440469495289485840009664195497347302787870142799939283495488146981068186316792055706041079935215508542672783123156167018493152359275886492102441918831783282770862689508724385099593938700141877176642812436702655709068940056085894559183772024709708494842317249241579363960411276130480966899732702653817943665137132628731132004314667651629060452344034279412722732057076999319699645121608508599993271605448330388710114265938778019803563391489205544903209964882240126638547822345019309474908626286509482757238374962989049059533896104808112932859261564323431129372301562993158897059966260159618754702519819068043264770144806765961312212)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [14185323849531036181218321023245974356772099698850351190034981844017019883319693688814480224531609,38483182627596004589929172087745329348551784022855182341505836492587274793761031151149968705255698925137961268378,573444107586085860275020115347424556571856316549237706654009946948374616357369828102019413216650089051291,4697654129345215391817396500932524308946806969576785025777689421234022497274966207355949999698398744787661980,568963797548923816219449169068040817377909046317595680042027222870652037646927730821266324017596443243677,4697654129345215359223825140178811592320667789900298869593726682968390271860044556105229632915321379006559390,568963797081648111722823509453649943700886890051403529080793415041268021473804960171873371319271417820319,72151925796941501508868752523511150989726156636989109186007902950268248704533626805554077711416338150253056341153,24895634993255736904965875184717744933636214715772347991466118029874418869838438861835603161168673426667999497181478048207349532307076258,522114764616355400415265112070271108135383670445287587411575976739651138679858683900435267741183547175364908210566308,4660951425692861433089147592059882945357152430316647702315948692869220864325413610887659281774796557892301993,38182514079275920859866298069043971275513065448202980612472922500154173542052358044909800258145945981849562100907,6344158335558375323980313620600229134436584349692623440446970815038557476684297304470133309230019212103423159309708242087828934000771025823196099760,620620080775840645785502517615563890253320828201784107253591040432487928963177988921488133701423604718552928921695414,38182514079275920826491500632779751238995476986470262402021334788206986062714550848469235210483196654199018468535,171958756361071284025674667037339342933922075689382988998997157323550223621677590621531714372748555378977234800256349580302595257,76360514105272211220626409297536973593554163449636829223076894779959760120554955076973843939605270928663053972673,3046560694210987405196565714039810706021116278840551377164551420028501340645449879830316847833203992744130251189980869828,379773847114225313501139165746296458010391833558357204728559375085973469639441728911362790546529970134969639478660023564760102085,20991059122413847315054274778410057527395825611763654930687604901245410614137500062147820073372859340118349834569912972063943,1287211732179710479923003828034530023187665664093730009,8478221253777267213510379962147179452601000900513974953487462059279860015212022855791899610035599,568963797081648111722702062992445899553744873629911579309783436604294637496523674982851948235981269874064,1292738947012793490483899048188162174570052439018112602957168688069407499157222388952820485714607607745213142553986568022044485832013501782144411,2562385144524212935463177637125724080578366701021461298622221408203586062281855857290239428390468507845015004298329830815,2562385144975188253885523998615278224274663744507247154502756938243876886376730455385330530216515737350290101612732069281,27098557110553226147544162929948066,19807763923186488701383812064063438593617774179771507911582364744826691021228904805466031464168643648496953140788065197936178458569848231,3291129292574879634838055967834489757931076351808674679037426774365760683083589066943873697212620679816226701033516770646199490755648826785395213802181587062639519363872180,1723345525675856762933772137909,568963797081648111722702062992445899553743227321836145233297519332711750587796107007628917271221854385594,3105563370262254316070996079084467862886251118897913301653750707290943972355022941514362178711652010329457353766368127691348907242940,4660951429520617020328434487730341480109389070559515980323396922441083957905386109366374978899175175796929992,38182514110632894630408309186320996961586871281661007046579524538824406265349235372225952865401531365283915216375,1463414912705849014305422020386211686665193131740333657599784503341077855430617752047041872217560789839273241854696230723438539853516328591799807]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 119064778628676856577005134932448231408188266117734759878342734941922767730947349732512699927834887321149683483978795754164443935040411055460354139297969118243965734300353575767434459143353822221331596857508622606304629041903000715950067845918103263736185344863815387980230764970440271059375337451847613036047391476553478250303322272652875201999534463517303875434888305904236161424884576804531414710546296995809212697056530483167643044886319348402929047626206447453559591089263419517935614440176279164361028282204913540694715464047516986844613609324785833858032241523513118451955485475228509618498119093997131615764447997481627381831880435752402094241319766407454987691349725087334610478272439393228407678880015636086522552452212358902215410600895998737880342612283678328601846066256625662026294153165171717140301733241816152590143826335590595149869603351044883283346156486802948190693681480355611687624866746536600361504672558136132013786926615605369488077383544087768621142356577912671554773814393272590278805324399664883615934404668149992114435856565975999530892306720758840515851056702674855244846095641960961676309737616050547371177964389163888562198497029168164480463018847695682953183868222716849769792295418275470344178514835786901907103079203492989026498876810466654792216554253387783142983403646763552178931031097884994707326669882973692749371692833009428790246545393900414376107993343051816415530048011039541939453525935871161679804138531052378350013075010107717730350694155041580602095964480707379205834479607938253871568345167173338141882670837869873939840919067359245113221259980367130121406056223039749968037316188841101122605679384605534519200614927144517370161189550535436355688247649717281625984974264343671108937572392419473401416928952484968898815147109294993347444698526342615793622360514477313713578452040251304202235703340179219007444475254008263588577472703303478635992314358726063329428745496738926054273004228122060693216276220663929449112056436939293260077275708638390596135634340549670674003317562427323543406571766514800020709919104108261021953596532408224025975193851999440532156952648567836970735751020618772233906564548115214485005860690387873471177770739398916053606302490594714595100414598340238295293984067944751487650221397378814044816582141140158966421462902341763822708582529841009014215554304461698055010084618669937598946177792803195263740408261661441869084943160630650838747066174878088822574637495820938932567307798529695757098517205862260092235326057700129541007795785351163228407557735667460526938386077857995142315454267548272427998004133653007259472459058791573651188650732310010893885745979134325397001763993644409444323132231835195547717441803641629427379604889971822408059016585945142952581916800930070689582214750050665451669338327857823711596910549708461850225220531716038444605944812172494675914817324299183499687535299573812492385886109497462688743671667692938858728628)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [568963797548903444862489583646980850123029473012047070469692703975798039860149059444778422973104472045078,568963797281905065372375764056623705230797285673357619217086652649117787805186056114633980818546252429087,581529036347038422503896866,8478221260739914251305006807386896289914716780166263647507800658673871018773525095880870129153839,100895417901880646188587838739102760048941882462610293087466299102950957982653292004696213020634887984,34400779250851853524535127854823219,4660951425692861433089147713506344149842903497093282478884602330065800247245343160230556659710817071114860341,379282492154376138338211245102833973927128782091463776444556057112465072895452171827618964785748856479264620681475894,536890516939992131396158883461111011041305031309172014924743523100963153396800137005168884020083562188666397509400375,65538393181152750792778091111537074841105910036222502751231949307743777118649056410863862343847309083835247998776,65538393181152750826152888547801294878528124073797057222580342645943306078954525279622646189038843881991321007929,8000292136371018525521863004038615970118891772649469761496257382810874503782271151265075150495256211806598970,76360477402572386522163121597606271900485731289173342886689534661971820865300811654326632056145989217847762597691,72151889094243864628509959857511175486176234596059817263068190481152026897649702542653526651826613271430141425468,30994037522091017407257661631084350,4753999269073766559479314790207,27586176717297989831714265102956353,18724296300861998527270742314999097192343881056891363428164082946718709769419712526056849683560260,80118145535006691931097194492977898794648427372878827911268860794185087839370337637796397727798365990597194528581,38182514079275920859866298566367207686204333300743534013253804890779923773590960488078896986025982097727980418886,379097091096466591317260263560115705918731826037342931425933508655058211990583376916093045291919763517171059223904906222279702344,904031575804392245143645056591249485087679647024527177,2057532671439407640837003047025247892808004436146906955753727076610199432624296683253359490891,4660951425692861331232375300034116809144264518216061960013560245853202972653717576293223921569100571921725261,4660951425692861331233370189444304862257529415487749860543993047366662393025145681033969298910092202602510158,691525556414523753890062488331966782486358,38182514079275920025455618457879484900509814933262185498143844899314970293161215148972663572698663404621197850456,2562385144524212944424890802799147933352462547460137876461592287707173072732451696317061744899903591597755248130394273625,30507051717676777895601103960848227,69453588510943374591517739664448128907294336539910411784035857886560790818940163183629977065867032420,69453588510943375441672531258661493158873347498607661866362493468059051711385244207130627360233207653,568963797081648111722702062996064733909343067480588413721220111375674470797739158729540560025066691213158,568963797482170147274968060022833545463557548719311984153776041883606802583554706071836337001559136253803,568963797482186443562778735911523693029064823744600395900925369373611891707149541122234443695208603432812,568904646974524569548605856773228229283842951848056175277232371151794305281458634684271249457740792792187647742293869,591068275459996464105446095758661314976465332428431276296975364415138595610699083555946373755604618753077398535780206,69446368038885401280234700076340410519917486358793396531118327550584153539272838682616817828351489440432793958255,4660951425692861433089147592059887468817056885714309693232186169095007793784939335654500234885128462033598320,38180561969196181880692502769033369776648570295426490696117543661314923485983102173330550033186945990545741119873263666837362,312791155429172772461854126625890157470720842692472003682620330422569094783094104379637133888275912842695760291149683,1400961865891750084465633453931906457913357092866275188,4697654129345215391817396500754658613179417137319226303403433965836946768953221613745860711647601899218253685,312791155337428345872343566531928505450605319049234454986939078508801737636794222718174972007314898172903945771530102,568963797548903444862489539181008889698786602809053625996320377257088903696785616175084635536516500797303,312791155337428336848632575252642099492082310621187998776320245467579437394932246312643139968139170502060900379375481,8342086559834584313290376172677502388850883418304449527544237795079316712097701437494430881006382438987291778757997352971920107901275462468638979965,4660951425692861433089147592059882945357192870236648428275640693391851393771424066604293092633518213039241088,171958756391340643522404178415597090305770316790502463225280019695517477264731181929443788128476149385226082794800328027293202313,1408686131779297359789430559730563332951064260395781931499459419421573892040910728896154368818028831494624766147021348801280693352337,114580359883469021430426898374403696128351859006923813697065542562878637221590192266739107489621830390772289521627809032896490010468901643392344322586516,69453588567981377546690615766113454406981359863122039474248753555221468981866375984390618329712277402,139172305585579873602451759207166046266885319757360807532173913713882480944785618600445682945993324444,69453588567981377546690615766113454406981359863122039474248753555221468981866375984390618331322890141,164838389302217861320917777470398576543,63734712477582446339754042000704792901918051728414771619160295498013724081110000577851240250569431234912033290145,591068576128544780360652820668624763016558382585151883648379904450708608770742979772103962935210007368799737820067747,568963797081648126145683032560518998474678911508038984975936211044327984978793205615122487660123544205220,140908472136508112428085516793500055461,44866987882458292791203556962351014,11630828274862150773603912865537118071707436381764909389727424432082602111647295998888913337182378746377058115484633174353069215792084910,568963797081648111722702062992445899553743227321639985804066953167784264535699524611054564520923962128303,75759250501384473100677502979196278904185016267284164472150893374795570649135267042283328511186389721805733607346,23078538182517959158532815767593504649293856043908127280514826587960480822440886351276245426936914288751076248652981985174741449502209974,750383942218075353909756189144602715726849110619911463408534705488320374368841323493544593053407223330744,661253098997324130201083097298992898651394884447431502877690765923453223178373809496241992889481666298002467243276217,9321347339181466525010730543118533725310719975651443640578293317086275773267450492964585176018930779906226110,1077386674576034768651142769521909340341168148917985193441596351456991489892151669543364327590351205414847,2562385144524212935463177637125724080578366701021461217745672415719189518441995264092398246465407570426218182313632708545,1408686130622429188858176840152773166899680479485345976839538290637274771740404658892771771881980800527227408952650864193124465489862,140912771868642811287901126135428265927,324949831428865128760064664052701807922064870912101119295766564144740418815386003568473862348597965886172623199200080641816377288,568963797081648111722823509453649943700872078099882480146672647595883066672239870748167369349108668151755,14185323849530186248718589460786621283855992635652869350740190659878729685793535507021446487586764,1536600245798947221269492685956134404037661177237663671972654074760300229010203908510319741678245063713447466535442012047404129839993634183821267,341204373096237824286858198202302815998183181373439624920736069913135111066169661175371671988817224756827473816091176026786346967,154930280591453636606429197730128927667688939206616,3105681168618019096021921410946581559421670066513165723320140805396564382587618510926531452328110195621471999406734388445358072117209,28098227841687365009338283425142104348226989185701099645331825393256371287100436081282998874635675966384652148289822724831200,60669120781149981170811736658143068284333162174370542426109922,195416880732117629594675019385845954531,12721086361303743013802024814880232124355623492507550793767003490489148887370062300779720783319662990199728719003221832543546504772696036,272548555347196378149971194636319506505496816408693001165866535182434236209682675397343205,60669120781149981170811729344143767280217530247545805279967208,568963797081648111722762801050767889667397616588940528327052683117266390735857883551453193476418392143850,87978716745546604389347362615285212053036126461504636259616369684341170847600352932160603705567893606983048765440736639334399929740713617411873548908528,312791155337428338762710583019831382858283714848218973411529150872373311109929975457188080708622871900744616402597880,36835223056042077820277477251266553,2562385147831272935500725587349562035158212101245972084986939505146709815826424346101527781159609226285932936328653158399]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 80661165325918779674460495209616905607019507377317253121168066977581392244601781679033687053901108694645432650632387166755720058078573616925099736250612014629155347197104078238794179301005344121867056371634102222885367949473747773405615979479271719515609532116857217433715276768241920966499716343779895663411084960706291234230825715195028273072792370068787397329720688194005659799490670587580488769300140728224692267246979786832400871270183795299106807673772698801653753263629291552188663137151043391682369044041878809973448851427270100099522963421765203926771910272881662174154413838000806970479729790383760446612251478691468647248198943732919425203119626820270644350978095426378020145975731438555344876618101306415683599709243394573082863231626627602215066299624652365220700409365323505775665533536834308791239206281769301433473871342243863356599521151323447910079318544852317159581887096480168614930673661102864857599828683224535681982300999869429588536963660637236508816808420808321252115810396926242152556317979460324811935874853933261072123585043159220438282998980374991065658306842022713913774863825580615973513802308159791926393435963358979515902699055234310617992528531607274647048986757527858489920023247244409099803736561074044423129046362168160982159777132879747006687524325801942706580692710256608267368626905331589999602148502503220834397413201549311081438990040012769072845617296956156277848700921802819251521217050382815145390962736940082658984329331626924658588740464127275044292006665412131550693263123225515546479492549996507989865880587166630242079004770568790112655990763747279928747599423976085754846771329708463562262929023770325688934909453823645500173872575302545229532296541632278657461613873462432262011802414957658524831640498019185461186148825866755414571026068062575682232067556810734406594461900201424059591669241589683751321332964009544719679747284685581081855020511824874355049368015673970261796202287831148995543195284734351984768924481614406844113782995979510474919902095095521598597189849277068175147708483789406081935877058134002050938406099526807666691184141605080939715563627515092198561282738532572162813317495776524982856218173612964678105550219922951105860178105660129712741126146707889968046556155166898126203950251576366735374290585492127933136772888159560926387814537048947758094659662740502996228712064275774438415730097810893686333348086167197289855041033836708747206275115205730785209621941970607751620404598798809627641387714652183547353279477273235267428347065036908987694401138762702848096021212535365294293298351477909719247163964046006898237433396349184008089195042609007687884461268157092398281722982615312201660479914587917723622581038053870752324342790772341253530279826040185786199862167023081468909776266959462167109581825994039626165191156497359878699141466079429512266419065033481439819856169885124127824127980200121123264986732472579818545469933066778656716928467876657752428174439019863384457125137896616159575850776540328461687849435282609863127108155477086558156002924103608689157391921309614876918556380185871389445296767847888546571939475666517488475630044498789526466911640145824293677539616650807744547989481109265621959212402120)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [312791155741122180955016567945223034557978658444017128844156644304270524112425991735930562361150712943631078065813504,254550014976578813966081417487297642155528601127519871936218875216564870172287006764456865881460861188210764283847866232898435077,91599602321542401600312034807690761197125135573719661060612146666054733199321450621770571410084837382,33352622122161019534702818574466590873045200647358900300617293610606508040,115653140295818035292769830497959753740,568963797081648111722702062992445899742469436813638018502174515454079802234756138828643648375887516252388,4660951429247210679715637814424262046022757202580488470379009773623819226800175627785414133854699679350110699,38182514108393149888230504478440318271231784848157113402524007965070488529923795577774901623694524801002613357055]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 740169314825593645084182208503865800901286128372653661512939067471398639863773105284884253954852645931500956438738522739672853231192388350856786883049466647601780150031418899318842099272141310026068140507731238420673407243556800582438031186883668760066779215364698535208041321726089631398686359276077211537721414014348851541447191277550886893829574814496306287242205661397906348105181328949132194846862153541992947760661916489673242564987312365864669667289963433831984166424609185270997637724953807384688814646733117133129410687953984539472165060866663676193706063418601488478562959106508455001918053677430026201039414510335629958884550303100650870145215930545733333738929189624926993070632675818444370242057930581605181653303098028539652756565183702709761255220482042585284921597236131185493891489361516800370476790682547170739298362737861309366234962653378847324440175225743212507382324911130012267582876994301819623873442652133911165447832184005844285509606754883600846190911698427987215534614878331302993913340166358731518437133876732762388669428562685910880350989318222327972806485056918763976832903281513551425378417522693468160900051433306221847152897544223092954977838616651025992143580900263772003018364281438405262851125907800179729240690605460675855821996353260072208694453353119704780757971493361305629651488663525603918885064260821404414181525361943837618426743542364797858197087508970726621295906244466602448636436739121891972348967948721360154280549974513547553076743399731485415144510615990081482076842481045201637876544625755475233114972839093929732534215253123018453011450630583130122032585265058018283716862402261347505413965870748622535981694285220137142145941701360525896864892510413096746495939540808485227109751378752352625729478368877993769399404831117646427000262186195974920915083581926902016875177806306932421091285371045720521616284226067963211453505418502618344740869050422993307849722075153639105693013004530814647543678526618648213978545504098748125630558791380380710420488946236217652443232016369888616340525397187795002592442625261130867760071307615472143416866261147405476469686339785151357014384757975487608634008845030427069224939449354780439203167352028571880733723034595434730462846481711649384334712531089030128007728454309207427715058610246619096874200851308715116588778065441049011321130900607361254333959628426809902174412731446745912976575144529357393919746434238724203622027727672526619674723817729285627124675723178664129827126903723192408813275515738902346254843509076288596141905354212915140708056243496611694187727007653487527964140981232106530264270605458354097930264082023005091194008524341518277705742527345110516663755203978738963655758291601917342119003629071002365561747585002203686491512210852275915152215444)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [69453588510943373013025154173882556120906913673539794256858022102361000955786061772185464309266102915,568963797515528647426225304318579204343115086075398096924140735157388621357211076188597638982625629682456,568963797515528647426225304318579204343115086075398096927064318371207641251207308956383794677536329415618,568963797515528647426225304318579204343115086075398096924140735157388621357280400830797620278019980639172,11539956790859082659362420520631973172234348526785922941604439795663782733259311763690739704557692845087136756057200580427253682853231565,1884094863103401032579274267333997421243123590056211990166163991344439806552346618870784338563040339082825875335732343989821520564601023916907966488218808548452925211305110807672634367]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 68967984662957277335336296415596864223650262824221868412218166413071480850487432383668228566129423917251733585969937134559709284576248700403720584576032657311860307673273877239928022396553089521009494812924394300892228475406985625947402486283647857260099882544161703676525250319081348339199550313414076951933970360823844007720219092087812056863762451561553390828167900623664047574700320314752139885156647257528232137844319392330030659192597009008895118598661152119603283521920463217752351324245956327678710276526220165669276788023760719069034874574821465950026401519527131909465307053514871064952447117628992535985286342829358456623581070692630285938014623749702170920005606361170048523892835326964466896893418109360937112954785141258617962164528899764020498202671333504121302266794703060856321152320873934209216379865711139528141476423232936721608127197303911694208994392667374337626909479175222042559770418070910812879682994194024569624464522732396352506672463225457135253717947303199353200651512254791912281568845057770579033799394138831922370435216519661499996204434266530783297832600712947702501163320031851089912648970008103497513196839204445840322013542679514684368946740580653058165393092811633814535492331191967068869366319776108621019881362048630637900268448150465588728531131703945666878734469392574697618349380681663392026226714957217134486805973890357807208013443110147183347556501259473566469875489339314528374918863254562784170616242079298876321410764211567988449445293632431896837739333428212326267359536745065338993082088701261048987177285601569492017300198725784335752490787994455819429024911384108243141727438089553655126900921781194809269377130650080452696974705555038592955594695793321330441755363635845099694475687380123440704514826785193467624603973073399979175762954835529817690823250695871113032386659569620600246961958065339159614044760690164615164054720495947227749908763300451499864441829068471116742314388150174177864941988746259291027236600613775409201470155739554780683753332862475338790424482223577640074130936175313566888237712588543912619761403163331198123055805067862316561232521713081518566892121683167598105681113854055228800633551471430415796614813582281198027999204907604297571477784339726108832926092644615392894426817850452583018524549252357662378079861896728251819605448603091946400502787892979568856574764579894767302458376943024189605413163122694346201747511164869069380226404317708193783963724718306922086002540573580393652193426608202600468234161520743345401020552425306380555132845369222217481000274962218961369219536279735196766094500278179897959047343721414526139526008161192476980883290057838824833669583844000617833146415496575338283343877892746576973978876027809223158343618586540)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [126335341539640236102104889457919045704091415798519332453646103113164869659898233204358470]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 327 s22 15360 (Replay.Compact.unpack 327 15360 224597113339324176084928298275373714613700837724203632065811417562041628804299957239057577747218245639610137476129503761739337770334023050992042600285326422982059612944268283626010487488192628664005065223415175196978646994959840541171979529929336378964672818360040637370280092253730435766728283636078914489627104330970638916348768982053545506695805527574781270764769561740469459865105145800878098766536029976436392667508899854065523592660391938150845678947349566444538300518085830635778847127093004597783908999758472295001628946278467712056490599707264798391074508845536691957537039334186578799523230910895199232087236356101422316339739149077935893954162976168563700366165477435512324564781205261787045851260314696885986055726341453237958025906828782090232257220765943244175647700592234654474454605410051012227861561450507702192821073615355606440674778629290888310031085909849934206710103814052265230757155219060003172518923199914218527163015912346324865836268814810875094940076209683800192572326415852030649912518317861214909349125294789603955790876993945696525794158745235691811657688480563483160917178347458874410102560730646056991138140551337342800402338164938610343247467590942497749740139531670802941838499340610666436194573505817237394144540964008649571368197966236368887071189767671906009403542325386925633429804827084995019746745429287177467778548567901693719004565281982304649011507145567157203007728691604224133194016787709919986495329127726673022695207622928094700744936857483745718482920039337988985653192180152863554505750589535239128004116323029657917854909290041147609113797474340921889637820491024039272834100405715126202417691148633562677097572783427506661530978362910283943417795222831611471146451146994144956253958682116669418906645761498331285180383456)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398010165652184312814805243819019319533088398785804238856 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15686
  rw [show get s23 15686 = 32566525367594646634398010165652184312814805243819019319533088398785804238856 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398010165652184312814805243819019319533088398785804238856)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398010165652184312814805243819019319533088398785804238856 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398010165652184312814805243819019319533088398785804238856 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
