import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 8246941245443)) (.fork (leaf 21441483431939) (leaf 39033669476355))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 40133315338247)) (.fork (leaf 40133315338245) (leaf 40133852274697))) (.fork (.fork (leaf 44535120011273) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (leaf 79716807745551)))) (.fork (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (leaf 64327134912533)))) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)) (.fork (leaf 4210967) (leaf 4260119))) (.fork (.fork (leaf 35737953378329) (leaf 85214231765019)) (.fork (leaf 85216110829595) (leaf 85218258313243))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 51129505521691)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428443107331) (leaf 30239724199943)))) (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95111044505643))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849811981)))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4309295))) (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 98410250559539) (leaf 98414008655923)) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))) (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 66524279136309))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 772530199529254877038446444568) (leaf 70926620696633)) (.fork (leaf 4374841) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (leaf 35738356211759))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4325697))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4342085) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276551) (.fork (leaf 57730333745223) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4309323))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 61029271330887)) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 69826438225999))) (.fork (.fork (leaf 4211023) (leaf 4342095)) (.fork (leaf 53331750412361) (leaf 62127843434569))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 4211027) (leaf 64327672045637)) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4342101) (leaf 65427317907539))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626072694811) (leaf 67626072629275))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555817045) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)) (.fork (leaf 70926889394269) (leaf 4325725)))) (.fork (.fork (.fork (leaf 4342109) (leaf 4391261)) (.fork (leaf 53332690034767) (leaf 69825498701915))) (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (leaf 69825498701855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482776611) (leaf 124802288082979))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 62129454243913) (leaf 66527500755017))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 67627146567755))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 65428660183123) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306044981))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 69827109511283)) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279095) (leaf 69826975031351)) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979483))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901611) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4358525)) (.fork (leaf 69827243729007) (leaf 69827243663455))) (.fork (.fork (leaf 69827243663423) (leaf 69826975227967)) (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022725570691) (leaf 91818818592899))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 88520954880137) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (leaf 4407695))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 101716973527189) (leaf 119311307055253))) (.fork (.fork (leaf 118207768879239) (leaf 119311441272983)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 136903761797273) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4571545))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102815008776219) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 88521357615247) (leaf 105014032031895))) (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 96218610196615) (leaf 1044890913106887354177939357734)))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 128104447402149) (leaf 128105521160359))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4506027) (leaf 97318390292525)))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 95119232573485)) (.fork (leaf 97318390046765) (leaf 95118829920301))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (leaf 131403384938639))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318390276241) (leaf 132503030833321))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 1074605100974805312646807699506)) (.fork (leaf 4522419) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 136901614182553))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 102816351084699)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 139100906021037) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 1104319288916514748262704726078)))) (.fork (.fork (.fork (leaf 4489663) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 118211393151111) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4489675)))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 4407759) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 133605092925651)) (.fork (leaf 1158785629363652716749034520660) (leaf 4473301))) (.fork (.fork (leaf 135804116164759) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (leaf 119311441764505))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026649)) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305))) (.fork (.fork (leaf 122610379350171) (leaf 138003407790235)) (.fork (leaf 139103053766861) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 4489693) (leaf 4563499))) (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4588003)) (.fork (leaf 128108474425541) (leaf 128108608643239))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 141303956250857))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 139104127639725))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 132507192090799) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 134706483716275))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104664576181)) (.fork (leaf 139104933028021) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 136905775538391)) (.fork (leaf 136905775440087) (leaf 141303956185305)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4473337)) (.fork (leaf 4497955) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4588029) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 1267728283084220674326203465856)) (.fork (leaf 4489729) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1318945))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1908841) (leaf 1925227)))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (leaf 99515533533201))) (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 14227767307) (leaf 15033171979))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 123154966773776))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 14362501206)) (.fork (leaf 15033589856) (leaf 16107331696)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 13691543628) (leaf 13825064995))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15033172003) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 123156980039726)) (.fork (leaf 131953073193006) (leaf 136351119769646))))) :=
  ⟨⟨⟨(jointC h 16 0 47 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 131953610063926) (leaf 136351656640566))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 15033172035))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (.fork (leaf 16912449603) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 123158993305676))) (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 123159127523406))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 123159530176596))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 131956428636256) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2236427) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 3022859))) (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3514507) (leaf 3530891))) (.fork (.fork (leaf 3579915) (leaf 3580043)) (.fork (leaf 3776523) (leaf 3776651))))) :=
  ⟨⟨⟨(endpointC h 4 0 38 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 25 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169739) (leaf 4169867))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (.fork (leaf 28522446864) (leaf 29327753232)) (.fork (leaf 30938365968) (leaf 34159591440))) (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (leaf 3350675))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 0 61 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 2236451)) (.fork (leaf 2482211) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3514531) (leaf 3530915))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3776547)) (.fork (leaf 3776675) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4169763)) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 34159837230))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543419956) (.fork (leaf 24764645428) (leaf 26912129076))) (.fork (.fork (leaf 27448999988) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 22482960438))) (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 25301532726) (leaf 25569968182))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26106839094) (leaf 26912145462)) (.fork (leaf 28522758198) (leaf 28791193654))) (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30938677302) (leaf 33354596406)))) (.fork (.fork (.fork (leaf 34159902774) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2744387)) (.fork (leaf 2891843) (leaf 3022915))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 1 1 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4169795))) (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 26912325708))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (.fork (leaf 34160083020) (leaf 18322407502)) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (.fork (leaf 24764858446) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 28791390286))) (.fork (.fork (leaf 30938873934) (leaf 34160099406)) (.fork (leaf 21543682132) (leaf 23691165780))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30938923092))) (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 24764923990) (leaf 26912407638)))) (.fork (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 34160164950) (leaf 18322554976))) (.fork (.fork (leaf 21543780448) (leaf 22080651360)) (.fork (leaf 24765005920) (leaf 25301876832))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 35 0 (by decide))⟩,⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912489568) (leaf 28523102304)) (.fork (leaf 28791537760) (leaf 29328408672))) (.fork (.fork (leaf 30939021408) (leaf 33354940512)) (.fork (leaf 18322686064) (leaf 20335951984)))) (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 22080782448))) (.fork (.fork (leaf 22483435632) (leaf 23691395184)) (.fork (leaf 25302007920) (leaf 25704661104))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩,⟨(endpointC h 47 0 21 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 37 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 27717927024) (leaf 28523233392))) (.fork (.fork (leaf 28791668848) (leaf 29328539760)) (.fork (leaf 30939152496) (leaf 33355071600)))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (.fork (leaf 22080847992) (leaf 22483501176)) (.fork (leaf 23691460728) (leaf 24765202552))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 13 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 21 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 29328605304) (leaf 30939218040))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (leaf 20336050300)))) (.fork (.fork (.fork (leaf 21544009852) (leaf 23691493500)) (.fork (leaf 24765235324) (leaf 25302106236))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (leaf 30939250812))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 8246941245443)) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 40133315338247)) (.fork (leaf 40133315338245) (leaf 40133852274697))) (.fork (.fork (leaf 44535120011273) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))))) (.fork (.fork (.fork (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (leaf 61028197326863))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (leaf 79716807745551)))) (.fork (.fork (.fork (leaf 79716807745545) (leaf 79720029102097)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (leaf 64327134912533)))) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)) (.fork (leaf 4210967) (leaf 4260119))) (.fork (.fork (leaf 35737953378329) (leaf 85214231765019)) (.fork (leaf 85216110829595) (leaf 85218258313243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 51129505521691)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428443107331) (leaf 30239724199943)))) (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95111044505643)))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849811981)))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4309295))) (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 98410250559539) (leaf 98414008655923)) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))) (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 772530199529254877038446444568) (leaf 70926620696633)) (.fork (leaf 4374841) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4342085) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276551) (.fork (leaf 57730333745223) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4309323))))) (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 61029271330887)) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 69826438225999))) (.fork (.fork (leaf 4211023) (leaf 4342095)) (.fork (leaf 53331750412361) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 4211027) (leaf 64327672045637)) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4342101) (leaf 65427317907539))))) (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626072694811) (leaf 67626072629275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555817045) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)) (.fork (leaf 70926889394269) (leaf 4325725)))) (.fork (.fork (.fork (leaf 4342109) (leaf 4391261)) (.fork (leaf 53332690034767) (leaf 69825498701915))) (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482776611) (leaf 124802288082979)))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 62129454243913) (leaf 66527500755017))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 67627146567755))))) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 65428660183123) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 69827109511283)) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279095) (leaf 69826975031351)) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979483))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901611) (leaf 137997098901563)))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4358525)) (.fork (leaf 69827243729007) (leaf 69827243663455))) (.fork (.fork (leaf 69827243663423) (leaf 69826975227967)) (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 88520954880137) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (leaf 4407695))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 101716973527189) (leaf 119311307055253))) (.fork (.fork (leaf 118207768879239) (leaf 119311441272983)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 136903761797273) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4571545)))))) (.fork (.fork (.fork (.fork (.fork (leaf 102815008776219) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 88521357615247) (leaf 105014032031895))) (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 96218610196615) (leaf 1044890913106887354177939357734)))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 128104447402149) (leaf 128105521160359))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4456873)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4506027) (leaf 97318390292525)))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 95119232573485)) (.fork (leaf 97318390046765) (leaf 95118829920301))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (leaf 131403384938639))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318390276241) (leaf 132503030833321)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 1074605100974805312646807699506)) (.fork (leaf 4522419) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 136901614182553))))) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 102816351084699)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 139100906021037) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 1104319288916514748262704726078)))) (.fork (.fork (.fork (leaf 4489663) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 118211393151111) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4489675)))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 4407759) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 133605092925651)) (.fork (leaf 1158785629363652716749034520660) (leaf 4473301))) (.fork (.fork (leaf 135804116164759) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026649)) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305))) (.fork (.fork (leaf 122610379350171) (leaf 138003407790235)) (.fork (leaf 139103053766861) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 4489693) (leaf 4563499))) (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4588003)) (.fork (leaf 128108474425541) (leaf 128108608643239))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 141303956250857))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 139104127639725)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 132507192090799) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 134706483716275))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104664576181)) (.fork (leaf 139104933028021) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 136905775538391)) (.fork (leaf 136905775440087) (leaf 141303956185305)))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4473337)) (.fork (leaf 4497955) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4588029) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 1267728283084220674326203465856)) (.fork (leaf 4489729) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1318945))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1908841) (leaf 1925227)))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (leaf 99515533533201))) (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 14227767307) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 123154966773776))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 14362501206)) (.fork (leaf 15033589856) (leaf 16107331696)))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 13691543628) (leaf 13825064995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 123156980039726)) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 131953610063926) (leaf 136351656640566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 15033172035))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (.fork (leaf 16912449603) (leaf 113263388508236)) (.fork (leaf 116561923440716) (leaf 123158993305676))) (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 123159127523406))))) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 123159530176596))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 131956428636256) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2236427) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 3022859))) (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3514507) (leaf 3530891))) (.fork (.fork (leaf 3579915) (leaf 3580043)) (.fork (leaf 3776523) (leaf 3776651))))) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169739) (leaf 4169867))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (.fork (leaf 28522446864) (leaf 29327753232)) (.fork (leaf 30938365968) (leaf 34159591440))) (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (leaf 3350675)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 2236451)) (.fork (leaf 2482211) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2891811) (leaf 3022883)))) (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3514531) (leaf 3530915))))) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3776547)) (.fork (leaf 3776675) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4169763)) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 26912079918))) (.fork (.fork (leaf 28522692654) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 34159837230)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543419956) (.fork (leaf 24764645428) (leaf 26912129076))) (.fork (.fork (leaf 27448999988) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 22482960438))) (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 25301532726) (leaf 25569968182))))) (.fork (.fork (.fork (.fork (leaf 26106839094) (leaf 26912145462)) (.fork (leaf 28522758198) (leaf 28791193654))) (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30938677302) (leaf 33354596406)))) (.fork (.fork (.fork (leaf 34159902774) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2744387)) (.fork (leaf 2891843) (leaf 3022915)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4169795))) (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 26912325708))))) (.fork (.fork (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (.fork (leaf 34160083020) (leaf 18322407502)) (.fork (leaf 20335673422) (leaf 21543632974)))) (.fork (.fork (.fork (leaf 24764858446) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 28791390286))) (.fork (.fork (leaf 30938873934) (leaf 34160099406)) (.fork (leaf 21543682132) (leaf 23691165780))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30938923092))) (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 24764923990) (leaf 26912407638)))) (.fork (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 34160164950) (leaf 18322554976))) (.fork (.fork (leaf 21543780448) (leaf 22080651360)) (.fork (leaf 24765005920) (leaf 25301876832))))) (.fork (.fork (.fork (.fork (leaf 26912489568) (leaf 28523102304)) (.fork (leaf 28791537760) (leaf 29328408672))) (.fork (.fork (leaf 30939021408) (leaf 33354940512)) (.fork (leaf 18322686064) (leaf 20335951984)))) (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 22080782448))) (.fork (.fork (leaf 22483435632) (leaf 23691395184)) (.fork (leaf 25302007920) (leaf 25704661104)))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912620656) (leaf 27449491568)) (.fork (leaf 27717927024) (leaf 28523233392))) (.fork (.fork (leaf 28791668848) (leaf 29328539760)) (.fork (leaf 30939152496) (leaf 33355071600)))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (.fork (leaf 22080847992) (leaf 22483501176)) (.fork (leaf 23691460728) (leaf 24765202552))))) (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 29328605304) (leaf 30939218040))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (leaf 20336050300)))) (.fork (.fork (.fork (leaf 21544009852) (leaf 23691493500)) (.fork (leaf 24765235324) (leaf 25302106236))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (leaf 30939250812)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,35421459800942293848067,43893531317140859200334999466348549,513829190448619188720341000,29856974738307892275596510602104842,1644360053834124907879560590187592116539415,25152079700950013291950002081042457,2795589178279578608743152335584827031729545696354209435677,42512821916204311943080085215842334,32886730854116157514563312765433374896712696565797,25151990491887668129870123727786023,43567269502090665129625028923592747,244597423595527730689204753130610757680,3169205089899514502266808700977,140940972082,145237708851,3644650234838908657026756775990,1306811905249702041557340940604628504842296,3644650234838908665822849798201,337644682622678749505226878858565652541,24989711405599679413259709092335679,147387617344,233962301564954217193286210091148644417,146314006594,139865002051,29856826167367962444069992996016198,3347527697054309484932488564808,146311647307,142011240527,1287211731688800043706501192404475069912759643485245521,3723878398533872701730916634708,26854801702185222375792807223038038,1045470398483157349914559864279439204421720,3644782025462445241332349276251,233962301564917945434128989302559871068,233962301564954213651349200758264303724,2206991148294064896001969964121238533673771585601999573106,3169281252668872079474821173367,212692057335377215059369014069516308601,3169205088866370713557492830357,43162096766047774152942870219264180,271180036964453118732863071963556090041,24989711368122979023220606944547010,751328401830199965595201289394025873053751355124289733,43242750948432238402841872903016647,29858083935000943687662457752916221,30830530399284353119650688324735230,3723878398533908730527130325252,212690516010896621932307325074059301127,25962722349988821341376621411569930,265862395022569459364472591800288678158,265862475835286759219624245176182509840,32454242362093741088905258800255251,2341300877963929563555027474510490168103188,2003742094175831478059071972453712238383384,2911758289621937579575088451865,25962682735907564155164629111148827,37321971159045143031472553543995677,29856945013238511299404873109770526,14146718064139723473149064192086883309729290225656879939403573383601729110790672650528,25962603507745050016945417319125282,289791500822561956476607493682885169443,244597423595537402833829644264231375142,25962752089563983807211123655053608,904032306555553959086944797447808493758212629883982123,122047429718497046194311240301905140033911867412784,3961659608259324773984574607667,42594189297145527381072347183255861,244591987919657472650655796081387278646,44542568424457712653901311507501368,113278777098418822272698911679437475072252835991868,2753282619418823563321563877693,1644360053834124851059899494347431228150078,41945152189828673927506035142103359,27099339509208760423651869536489793,566724052840124885009260776351737827049419198151064628886889699902958619631607311436802765183848963019074,30830976061325863755319075577106757,30830976061325863755319076650914120,3268289863133308068728265838921,200727545010068633427437175704557556044,60628081112627028909031300791645725278866906486594695246657186308940009806,305741587804222453912633502745214980434,2911758290802529200292499755347,233962301564954213651421278145123488085,233962302485982816232872466982086414678,4476666848432088471460024291672,200727545178486508832921899181491556698,200727545336963393126853765721211965787,1383005856507937219655295756560047774142849795557298526,2674044785497858175912212894047,904031575804392245143645056591249485087655456158093665,253903155380969617994779963607809233250,24502874109260193320881697697501540,265862475864968302991017218532130722150,24502874146735860711267074377716071,14146762533729744731634246133065182297735104927840684911981224410228060719943494340971,244597423595537402833757533893366813036,265862475865002157194043504385235358063,25962752089563983933327306921513330,30506011845625926320801136804270451,60186369346437253738874907862696655772940779575056912059647017110618935669,253903155380969617994779963608614539638,206045106109543777467506061348937240952,32453915510862602248077773164024186,42837340469862738669863241236418945,43486615319706200879726026239840643,60517653171083200800671776144085952994658432805721090614294818273361301895,60959364937277796883067600519271682623615303779939995353825219823684456840,45434994447018386152554990564086156,138791063949,138791326094,138792374671,138790015376,138790277521,138790801810,138791981459,138792112532,138792243605,138793685398,41944676733798531495709248820711831,41944914447302065171209562179834264,139867361689,42269195287456958222492404841288090,42269433000960491897992718200410523,145237447068,145239019933,145236660639,145238757792,59744657580237836744239652041274266020953164538156885767596383208293700001,59744657580242657656479083487510926143983908600838007320116615560295780770,43893452030941640426186517068976547,146312434086,44218049870799285927118155486925223,140939334056,140939399593,42593713841115384949275560861864362,142011306411,142012289452,142013141421,142014452142,42918232394773811676058716882440623,143087669680,143086883249,143085048242,143086752179,143086948788,143087079861,143087276470,143087538615,43242988661935772078342186262139320,144158790073,144160100794,144160362939,147384471996,147385389501,147386438078,147384996287,147386569152,147385913793,148457951683,148459917764,61069792878821624991427125166831454907823777460813599986187587859263164869,44867007691916920606535985130705350,149531693511,150605697481,150605435338,61953216411210817156218773917202914165737519409251409465248390959909474765,61953216411215638068458205363439574288768263471932531017768623311911555534,44217594224227918884573400583508431,44542112777886345611356556604084688,45191149885203199064922868645237201,45515668438861625791706024665813458,130279110805469487187167224528493482451,43893095480028267547037878207058388,159525209876696388606557190382930498005,43812342201985809133755960339599830,44461379309302662587322272380752343,19148456740462739700920832449974744,45110416416619516040888584421904857,19148456740462739700920826275926490,44217990394058842542234905365320155,45516064608692549449367529447625180,156864157677295512735930502871948923357,156867078403699560462169804471293448670,159526507950930367488157768059916390879,156865618070208097541899280269200265696,25963197756440607443559670334099937,47928989169108564383229767953013478721586818272888571958879554248004506082,37159692081219635016118158491750883,29857420399139886651724736125899236,37322020676646271670718814619046373,32291636424574613711617968346075622,3169281252668908119266956415463,3169281252668872081673844429288,4417277155666058993050818908649,3723878398533908730527935631850,3723878398533872701730916667883,5070913132336882697304813867500,3723869935610413541557664485869,3723878398533908756920510714350,3644650234838872628229737812463,2674044787859293618926168248816,216680227991626147812073671582868935153,29856974740725743914825768683082226,3307908780684068547398021353971,3307908780684086572792720855540,4674761435005335321266385850869,3248480404358026903089242706422,3248480404358026903088705835511,3446574989898129970780940669432,5031297842006212819711761977849,4991683760158820886944415486458,215350837716757361802056450171237143035,4575714142308998702819847901692,4912455596463820795851050586621,280485769175771770241790212776003834366,4714346501600092891192249684479]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 77186021556213310833872261520600565324388116071242530023769188956502128797017630963373754277029222342872200919105336233854177845055068281656254472834717240565070745889142389714392968428246998033890484130778771506462810575114493582180427323579026510916872382035327468284728786161646384630084514406121343866162068290793241612755664470903349732567834449008700067421007048688195315441672003532892892671653904634538862083565018639980636343810082578034759763895669927664063374875873263316076107666633912940547288103825238889105811526934862706325938235721858866265823059781808447644684776063555410424264839174894207810246493132142733805080740039649524998606533811555622439250121482101644417390952827548193545253823157305246582364449033164324254262980411150617467281010090453425442437828380323894523115252901036324269437486730155710166405575857241515751078637419050639983832808492688499543839091420761991680230393539627166000862883154374079960074881338959019421207370486703275210301919529970924652009338326274906482609534546347924382362735876210662677076802970891404310793878078282851669812607301481318736852979094589148868354913618740452275021682565436920616248127243542173761852190148080098448351846584328276914475309742491021039584432674583281464496369174593566861634059565262579570254450539256620539646684023424377257934114483885019586596945288361443062128458416640865141708409060509706443736986041171479750501683840964444726340631145586687650076011318184737398999579373662816521997356828804222340404259105379431004761131930307657298525352179372174489351170119002859073931143428684655144231689761514943430481000432119250095497668871066712387758824184524755364590273965840956676721774865102069702164593201887048541274232712638760978054695727595534537801084754867210982906544416831970860042583908880176903428864753713441492317322194725015723890177482804729130168020392438091680376416861885711450566360960025803951186716887292805371955428347915672633193335235809946292186603267572047668186292977102249617387269856572386045320580899389105442939958535000239504505765705527304081420859206773833768123491183802036158888843714339848489983281381916147526095518671018050517583069625860117442885006301726421230585684103778904606272086622007838383935825761849693746257213270889380709686739136826949522602716839816044460127201190104800765169858871933050265767607965602141691106190833994820099090794835073862673476660276197726624223140581825877687216402054407882494576429190834304727857498973410891563496122963988501447991777377166729647140200838474861865996627517502154101950095700683252686313368586955646196638775312443912296749475337725209402587627641369159339615699495454487178907661038824082256060517204349772193711613613237639414158873764068092936812809282206468235992831230571126776089706138500088345370725102234103080649096849916910660626592197263877226100255077451352260416118652193397070881335631118968088298860836836853102303249581555437618239688613330248226677714039607028573314756268919172366793110009433539812832427287610909940868360678368111428413725970791196190389483089450138583283244573125048016558880964382773234524864359101751504559054815064533451876716901169092809891006604966714468072506793310600266612837667324295495477140947288677476527912042421761495966634174105431806507348820605354726947805185847590377251552299391840311461886788913592018286305231306320179698061991295524232589188782428047713557388757673006806119253546745704444688669681416193069048150434658564683366775943164914650383462362011220306121508944975679387354426970880939750228894165460519924786428041005987183682099870729547735623616969678599212942221129669289842690903206994255888421090685231708823248972640520187491302123026801165839358814043947910560606653689735539883644329735593438318153122747342987524641001608042360255989293249978319563374480434755712118802840380437585046377530366924718909715135797673957559753809510668747800065288091758989120931096287752231823901320524977932046)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3090043417567351111140193866240,3169281252668908119269104423425,3644650234838908665829293298178,3644650234838908665829292249603,3307908780684086572791647113732,3307908780684086572792722690565,3248480404358026903089244672518,3248480403177309174984658391559,28559851264043388645279596993843721,29856826167367962444069992995918346,28559851265248772635984480359682571,25962603507745050016945417319617036,3644649025913053013600563106317,29856964829951874714095794441851406,3307929330356966659838521577999,41216391921713714539212265485668880,29858083935000943687647064321692177,244588337076039802588127547318951383570,29856964829951874786206165306413587,30506011848043777960030395153748502,26611551472501989533895802172477975,30506011845625926320801142173078042,10544766670267242386942714080437423178983288814222006817307,27098557114181036642074973939634716,489428234897308358608860281354606071834098302583949875760883271284203455943197,29856974740725743986936152702030367,265862395022569459069324686621476655649,265862395022569459364706811967606886946,1481023850745307100354381416260042961981987,30506011840787713996911619969028646,3479275619725248328983523385117586881175982632,244591987919657472651178308204752179759,212690516020836410021178806148493480497,30506011848043777960030392469328435,4061289051753091269816012320747884388777676574895160016710121957241370067011539508,25962752094399687247816819124769334,2341268975356205881830385713793776831861303,3961659608259324773984574411320,253903155390880393487528392235268411961,1726899723355681729935821061165183385953992300761802357419583057889167568352481850,25962752021863695313050305719439932,372204367015233805325378681560091398718,212686865177187307444816908431369081408,61953216411210817156218773917202914165738087356340437598250503425590989378,233962301564917944991317059540984762948,41216391921715633288841700593537606,34238985495089327422093531833012808,37159860451945310204367207345001034,233962301564954213651331188558778077771,25962752021863400093087530986476108,32453905642403350847595833979310669,4728248039213607473803321072649480717419745871,265862476172013705378482625205320028752,253903155390880392306648525745857991251,35957838158070603951602345933139628638858858880046782633808469,269408099156990343750078204944663368059641247310123606,3666789717468756055520180534594975302442822852179804280407148453794394,353595011675925481313622101479824364123,2989205819554688886890185199009368741319260,265862395022569459364706778965074809441,212690516020829156466243086382749717091,25962752021863252519134941309997669,212690516020836418285482280756957942374,27098388734991847698855393933857384,4912455596463820727671933407851,927979741990246994051872657329476851238452351249617516,3248480403915305045320213467758,348928272010818129802198241841128772208,200727545010089187232423986059018801777,27098557110553226165562958680625778,204715715527663444600999124053932511859,3248480404358008888690196353653,115889914381444375709577765880544577137162447720916326927645864550297848572211664505967224,156864157617870762744337563727712850553,44866938387828230500183356050051706,5358087406120805716087221326460,7400888807693729114871984959917691074080432924353521322316661718946431,2814859607507293618933214021940750292456064,271182714529760371142857923549102609026,446096283949101959950209669,1393964742371811505531895613827200825201290,26611551472501694385977413647635084,52093929536524157817490,244591987919657471765212080543328801427,59746922230573444431539229663469580670792183962892460227613700154824495771,59744657580237836744239652041274266020953732485245913900598495673975214749,19148843016445345784024781799428768,265862476172049973448723401007897776816,224373236911361942653075139968973571996040777703545761454867830274757045424850,1376971316158107821114980459682719170231806425527751380,61953216411215638068458205363439590621657099340581327595670147335091294936,29856974723800044570495402229895897,244588336937369965121498335071832543962,167496845293787693657021193155450933983,5538291874536401079586080704161320820128978155031552489229412932064112101890436166851582481291118477632748454038693745378,1043088256262292407530197862635984272581640928439448251523030044912366645210066119965645312800,26449272401930184010181749831209761,236968727547448260767086522290024252662352056466834517009813836582,912669211242444568880965591570558604096008848233955744759518787202969937509316978467781317427,74374001228800903534573348592125272441383926077588177592493591945477753928290214266722718592027169588,28559851264039846780347651235779382,5492981880747176076549215811892371655637037048379805864773,212686865177184894020486337650073015216,754357000828369577919151705594317165655875689852703672,757350158322919480542169669981736538458634340426322882,766340221518561770107099015748293995122968285590328271,15543226268591300556577157354242611952672121214686593735597626947486352755521848349654,212696925797062478553162010238911517655,2582536808068263144938748270197820596966990268292104228081881698614804238196962355379930281167629529767396019492755117029,338305401922484579823318151759835698155,4697651889053393501843874225518139874195699723207669044544325461253575225363023252748343455499798973874967545,17256204482166815040016503053187198420842711119934081581061796795968789989842637388554613960053759]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 291850420467048974401500267656843584560948040267850936980129710547066697557458300589598039164942439607646511578527648427969145943196102439237248206026723545021296062824438070861726678526798812040903546886974712709690125240418186638561161710976205454908036073737416479760841832043770913075262003846095830493600808304558921886200509224944382357515200874983074149252879010915896940083834894169349224242015622822992147727832120870472189962177898266542800626292859742761558236858223312729094954563503641617186350177564482571528000656827846076890068886115553195809978668610514463752127896080178350041564333454122475695790014932955564991336707467072087802297114229388943972771744011240550178171143537412092430877309902523595585523170785042565656224862532832951541369238137754599067978293995026478077978236243871525019599822198564150770261835570218768532318992029443800929984371753912783879318091247157686181668981551766687074454345052824412362757650541404399558744504493852714318840372435623281258475333041139454083612013219922020934190122722633634035258202156388555655563750052426454974885927591050866178308186943551230797604093741915676533135537377247071176414261743604306507069902614670846879821828866726835688801798386957470945136966437899800184504938701384842072108445526695162844738661359578177080515021416922296920587400993871598454213249616838098030469439202622490202889823972997838688891262548249249775058732856302572317338479105159073960487806087980267357883437804010881815889335870323184242167256808745640283466219023405663890810030652363190956716666182057239344538843814036351922906857798318734543084248513490454791484750682189598431005648080638422977884701863862982821663726415820935268741381110936368060210641274986814881728842143376108431121878321103886249416929265159830176509014982282251756286137164056036088360933058082155674734297568922745775084280452079171969742406412870756503531907168057952159730671171726921251057479586652321170378795960248917906778098364890977939609788993954491205035598862535008707361888703787130176777270677414651719079159340535685925350679315290673030457240199824612509748089055932344666724223155188351238717963971699378959890028744440364786697173312414563604340791647852220949232254364075688313495188658328214737550835894041027534468937230100623328041385363666897775088943276270562165665019825559904554623071804451245091299619165821061246883492031649049103097190808767822919791639248738453940607953618187740133451483428722021417357326512363348618936283161305275922556008456681489726304663154389620148347837489018760584118394596487175689096700343167758544135649904633453008214198208861080975325338519149133424668198270000975546959585842697829647574845411870134559858641875789999036439199729191609053316186415677813091062101064491176035999278536322612655456343233203102741245999210985308623297459334150825454569688457448966078964199156449429883865343201321948465028869037884253117468000358005783605522885016162564858641716091627060819774871500957158996105727093176062803438776390230113525093833452718458567123058041934795279140237390755853505169769667361951305056210808424366017639782090283981875546615673995484756470268192278817942800227765319346719426428604399799020793307333694425773751661085513118952392562967186)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37484250253796350409202511431046188,233962301555014424824607943530302182612,289791500574969112473386983034631886060,446104400660633770826765572,343615741612568149783125404800753407238,60628081112627028909031300791645725278866906486593485729568966203991561480,9024387452232821558911250618473614195940164889310489744653,29856974740725743914823576639247667,2582558973650901220161830796852493012007836822111907549376600972535037446016852199717559524373645604235131443486363063615,180791640716103037802978328794078909761,26611551483382321910427464744834370,817862572552223203150713204054817837108603425104050495003269961029,3971604240612295381216374363463,285803329829580036330057194135986017609,29856905399158139304706844298581323,212686865177196978851373818865549481294,200727545634048443732645679314963469648,29856964834787577434037588602557777,3644650234838908665820970751315,29856964829951874155576872342689109,25962752096817538850997489246410071,29856945013238510993142506262533464,3723877189608053087101741962586,29856974738307892383735682780534108,29856964829951874786206165037913437,1287202962679106736687261877917840783126101621098419550,305742967166545125882749791263095395680,16415090826825700055800632573809323406120719713,3644650234838872628229469377894,289792230989307687936742755783931467111,305741506674584039602324779197553579369,29856974740725743986867969826723178,25962742176372263093350481607529835,29856964820279139559226904380085612,27098557110553226165562959485932909,29856974740725743986942745207379310,154873236647647429155663556892562298226,180789044280397931634582743388680099188,24502874167286566609022247913330038,212690516020836410021178788556307436919,212690516010915964745421141548668556664,25962752079892577412450068075025785,25962752096817538760938691644265851,37321971167507476194809173950993789,7562648487696632953639987050439808858122255790888764757203283380442495,212690516010925636152086164764332397952,3307908780684068547398826661250,25962742176372263003291684005385603,29856974723800044570455812831876485,353583896776796470836774495817057768839,8444846463801337555188846235748159536973252242816644391881460162126139387300911142540303641515400,305742966938749651101484358611524523403,265862476172014913714006429475520648589,212686864563100137711684613937781183886,281816538694100431234539093872640005519,354245183993957793293813470082250151313,233962301564917944991317048532981880211,455767690506018993347859862,35374384433056663080494796507846039,719132299112914919468618880763514126853714602452559088191245030810,86579500948362754298790164496486103417967191871983794567681438,5729372114330389447602630024522473972314890350030119598246295237989792,25962752021862366931282220647486882,30506011840789780320504644432991651,233962301555033768375573541551139198372,29856964820279139865504664390112677,29856964829951874587979611712689575,29857420400348812579478538015905192,22068687851210498055109441380160938,180786691055409991231495137509729637803,30994037522091017587401644041541037,28559851261621995177147189905331631,981873342138933371907235151074264588857644951395210673,233962301564954213651349202946281674163,904040344814216246511890287541567807235314452946589108,134472424053356799471116692638978624781721787176379,85142462219176656119192956912268584152870109484488,29856974723800044570442618959861193,3169272790188170816862733473227,289792230989302851790598324310127547852,2177923469780758495919401224712934495098319,1287211729547928504647561370817046115738516938911126993,271180036964461581656105927390750479827,712446615883848514610726840565111874629337686913586648,281811021314183953288591506791925552603,281811021314183953288591506789509633500,3169243775968373949579543352800,6204239429166726690152665697362527573050348300511170958837,189066380630547194063094135976780873059254052981410963772793285796365853474025052104748690543994865686335757344623583505718975839813157787135]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1356189305212957519310093164142676194133233922793498372655142960297194492998857034217653747995289680201462367668034551657482060087380166468305447461797364149128728582249163308595205565828831474901093707046563609982473835156016692733934712773242542097751912722127765887843641545108747440984418126055062842539377510297848827895234312546661242276783902721187677158307246667333506047264030540301182735588783535204384281118725772756174801998644979516314387690693987898790112565881285506778766973563651984239149609794359975314958044793864149485838973183517799366842650581704521948435564481350438547103323513949821366871031928176988080292175191382028905614117983382833854971609116664603028763362540163730996888926750367064016670079765618607569464696887078009482472782838328006209008564248883669301380993217355407845336404072109400519374778646710785941949307449413884471850346534286119430098298162605924107688319632716889294256524840650039877196545823571258933020072209149388050288664486686985577593341347062173997958785487851743892734227366553048788978904948212961355671754530098070993623298632814409863010346142680549144581827003764133186415241925203330505242957603895852752373341293233014072795138263511839682963478833862162464843542098186684037351726331755037412201525808676096823781276009907634713266357690009592285684421214769737222142891959787999450619614611740318405008809577231512566131659069263863271723699515225803274068899766643581161537806031160391431185584614580222410797953642152620409891773327342902624637102847720320709127244974116870112575435108444870136727976546186007489723933461105385607489696389842669502369458101000388156301493656465787847014048672017049437122281966098368252522004233026016252401219636130751745342306772860862775078542365820971053286699299373781278248427191806557808071845074901644231155413563476408808673894860450472302338840555610164508442309228034992750663708241643198372500600038359712556175019893972939507021672196341191253288377464240782930727459016380273325741315951923648603252255269412235321119298180092967323028415691936929549245001645199943667675573898330933717807908917673355195473741921002148375993600202893713323283773048094044333557465426011949889122690560237304653626150490933632035369725158387969106955365171029864844805915672044166911999697614118945160364267414527545724144680891827499806403966325527332074595243902929538436776763040172130872631918513676818872245597526257543328704544364910923514054468915323149586278896356181632554364902420758419987920784900632097894314651563492524525319380584167577088663025310030940942891012925150308579001904144435838523680500754295256513367232558062488862874610192170507877182104417188427308525608538880420981986146794471102375286854952479690558464045795315069670372004936493305004175362385170969791632566693548815946373258106616375320286374546620790762882196045136049342725926827736605684442186852925053868274781848830867926374822172353393738283233936934443393697846221753950979761836419667555913073948571475926434990547490714837412231688021577776585436196011491371120745583501376905780338979592893512437641071490172817181905604265848264389516639618624)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3644646608061341673967591003705,351586728002387961548005855961689462352,265865153450081387399248813215248291417,40242766921589419978371396194014810,265862394705648344612942549387177367134,27098557110554702031189645816436320,265862475835275876673440246468148991586,3424296674289254944445138776761519929135196221076555506305593187866211,33103002145452433817909320525551205,1644360053834293209694398007047724105930342,212690516010925636151978058582066206313,30505942510100885079679265815664234,212690516010915964745421159140854601323,18912387768173123481677744483211432055469774450,28559851265248772599962280142050932,218001829662727834746766376423557011061,29856974740725743986883362989512312,23059329904700641910780984190823566856069158521,12132547385303202917453757443495250948194932346,228784110431968415482502948973080429575070880858066254832233523281359093896123329291327099,271182714549567408672370972777689912957,228784110557950208572770377688116324470040202914987463334957064193314307155352540809107070,4536115777825355249546074101375,54455112777958980425344,99836739813499424072011351758300803833543452782229172455380609,27422946905149826026989546490664579,484814970777868088527394436,19148456740462739592814643741038213,21905774902143333542426947486848646,23853123972656866553195402505590408,36672854840491326993900825301063305,25963197755239945819331059543709323,3644649027684030448490648082061,3644646608061449813135206028943,3169280050826692261144004302480,3644649025913052998207131883153,3723874771756197649870732564114,3723877189607836879129082042003,32453915507237153225034192329905812,30994037522091017821621812698257045,3644649025913053013605127526038,32453905642403350847595833983243927,5397655544949697129464526444184,5556111869978225804651614344857,5516497788721093635854842369690,5358043881839388128300522247835,5437269626206829298261298419356,32453905642403350847562831451166365,3248480405686318590380841637534,29856905399158139304706844298483359,32453905642403350847580440816522912,305742966998171982208312261200453179042,29856974740725743968868964479964835,29856974740725743986867969558222500,28559851264042208053658877703493285,29856905399157844589160423312758439,19473292221276414624823875779172008,15903211768245787010152249087956649,1726899723687369973529437032989605174945829577596349721457784580985767235622966954,2003795266946496588842850655980383863051947,265862476172011286936547585587996530348,2003795266946496588841817638312256127669933,14146718064141159144235567124089914201313775356557168814409888321284966526579390191278,32886730854124797821054468377034102546341315057328,279012482343945399715616993534924909168430927735984653185431304468066069820781486160746161,447606166683197760683615782468577704922341420401486074406953391794,87784704481556997005446636065741975369858844117320889194157747,85374297415168511592133692927230231466075539626646699941205684,55635704398676391728821,26773830569670458128924066040616630,43893452080509369971880380652951223,44866938387828230500183354170775224,3169280052007283877461758482105,3169281252668782003083959244474,4728297049179121278206568344148675895746467515,228784110431968415482664718523298315072286281450173918098318894738851885153924764320765628,212690516010896621932307325074059073213,29858014665971545108014037271484094,43243434330021911487787169801672383,1053717844979177208324426795761812552790788022872184512,128627666623434717813040380341575231875032212707009,25962752096817538832985289760184003,21905774932368840270103697900541636,2373971973440353332822661843203198518171334,29856964820279139541230102888486599,7405826668988153937402443734804555586253220656032939873992,33103021952493062383989320865027789,28559851264042208053654481267594960,265865153430275555696502343447651555026,306416910954000917717376615770104534741,29856905399157844589200000361731800,30506011840789337598651277476894426,229802868490713557636636457775864622837902756161434868584277709964042824423132,41945746405877330293529838218581725,2989201166283088550328890788211269049587423,244591987919674398055284646012853327585,244591987919674398055284643804702349026,30506011840787713942842038577436395,41948588736767976602444545603507949,194750936535881156862761511874672274102826211317489,1595404420911676969007388216165292910117578776242132733,2308595886605814757216916190020372488525566,37404487252815093927437968328398591,229800659810538139272785059305992033335958469035697120398556706230899768661760,188919649959316047218194938436121350504180707202826,92605518614333967832072522342765572122193539310206604696524558,244591987919657471765518364900140160783,50910691900249044503223380245358455083888657178346052584943134590757148455,244591987919657472651088220817162934119,28051838355773157204581529014526643314962855667083093503887882402703185768,1629755115316355009914005249189140777248960594585905295893922712180964297022089903245997119337,229800659810544719282341788806422808785228107643289088694028075479500436903786,218001829662727834747757170540064905067,2204271869835195915094222560321861429084474698950529562548776808829585960441075830406787897302,126048801236877823287881590028881008293831646485905953900404413733773273702672314182775091350359611390,229801543355414971437835084342330527005670345722161878405127229129472976197631]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 78177328040385838181342090691506904000255376177890648037861212076664961818090367170302864801270073867442478808564873021600746940746514715580460674049035866054136680658673900968276230412588304893662745216053552418217781380002507700707183977101354681592029704975898343720381295530926887767139282100299377781256139948944430616472320066473995459104673371189114899301966327377681592429569256503843738348211911226258602368938229468692075799060681466593989002411049772339213893831584684604522294961191101507877284069097740616416752038820585739117932195877502201122751368285677100873321344042100196082082546872612973768801115807444274668674008000734987469200165967411176511330263772426420284453586622583217336967200753842855352100132501723397564720217774112966235219697328775997078087992524889806036667834459675153409370405024385858827791145906317786831811390224303399884149458407997252382826590503253847619067067284305568888673601109952924674955659205173988031011513772961209446757100242644076803309649860498117862854316792120350295245950459341387073583309366255455058196855793306888506610055918762123622459772637078438768240978676494931915582634646940567364061943034792862927497220405638324079066924688192887929088425006368190227550061648227327437383737045187490331465005386727470795062172573089350538168084367627978857274624745111184036276212169432799708530031384450485149046500700089205885296193977558062384807955107023943373787802130828390178072806122929282960823420497921185114162221545057605808195975705353758912927892809443912867645125221346043925451336087754382151780030989206909870284267920351073532592130798492194284036839840253385474451033939742049215636221759326952668753064802344900023239531257781452587029271662050232820635414481852043903628663676797604241229401316563168202900734592811009108661730677728495612048232015985676803531987533698214102844939071957850077270294683158244409693023461886362132543385093202426475864358161119630282476957335243030997197941495419486635435726351447024317183641518840709318291783481919051876805697889012884565414747953240199934426062153342696080056597808469831551679709757981301888307300814823389407183668775355964503617434452269708808617772130339019989623412559653247446366611663553726597563742397447192117611881491186521991333309321133489156645288162459832990890247198295076821472073471339841915074540957433125520647195560239359038025735985131375707549176675050274657025231929666199463326567820047977049965028447596021877357485171180509892409415741617479542307469740167660419727511452634527910612600080244969419656789839066503234507792780802762485591735884881432768591240871621131791179541395504626675107696315731938799345869085000201717679131893173524184163887831156756841429518812626286132425025237133697455606837584093444847950912078235801552144537949011234113330945757234212986861836189682491657350162719676653394788803619703013762318280167343118424712392377406490192177053458718747303082013466819708795734346013790809060389173075148378511561728659258176588984487317823320059714893253065022865423306721126716896958344949583988196697527878879407433012456635616507891149537373850202007661166147600885159800012757918582549200042832770256743884193847524775132192968936441720417179989710717866896608201680071801545617312830456893038246970286985465597068179713193200063923116705528)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [229802868490713557636783577347787748168305157476041298265905108919772450232320,229802868490713557635876313047734925825738760052490396912719370480959049537537,28051946216961630532903816237236823443345397933640500700864521059328432130,28052107976641633436742584239327345561129439756507035944299407680989927427,229801543355414971437222059186123866110033604151878099778003595342615099054084,228784110431968415482664718526110677341075135878403467960378376044309531132489131044476933,229800880787765679141878899826404762638801453120672279629715585777629532100614,28051838355773157204581529014526621531574460743881768356297778528416274439,228784110431968415482664718527315880874269378585059939529634247996201183377826225670952968,198944716284434685508770669588084818347830628848978777772484341916913583886950957830379529,27927747859988022953919864669492023816961526425859888177890133792867340295964262766602,228784110431968415482570358713980853634988044032255370822276517990722291374142363035080715,198944716225140992310715275701005208365111374129885677768607863789315817772649082962941964,198944716225140992310715275701005208350144866255910414022479800743481684237587053099718669,198944716225140992310715275701005208365111374129885674445212850690203721940432543667460110,30113265196890408210627130001906307908417139172141544564600000010285744176277580781583,2582562669242484559778820190548947035483282119497501270843442046995327806575731472967173401515526186813015406129314895888,24285243679826781287929110803345362347429793244129689211678970072164715558338879297553,15421683466560422526628917653586715790548146652033655222806301164522925264299157723154,1108273905374726548308021080763114300020477753345264739874051933704566477449596028208629946387,228784110557950208572851259175831873521486357744087899338227589725496141363309404436142100,228784110424557721771476482021211674111375221404664386818746478524252274872434030896060437,228784110431968415482664716880606120019869093723434285403027871061573665498909267695867926,1629755115316355009009379552022608000502312274205531048460681576403838995043622058173219575831,1878273505521980275033140033913865809050673938712090961775709784646933003489154969298716956699,2510167995741372078709286974134359796652065,281811021304280432974074240026029594658,2236791836264031868145130509721296329561411968355083307954563090956181103116260568932939569189,21905774922697433659117078279460908,30830500683885788332508126117271606,271179955834848555524960163888471218231,357452549658928305553206149963001039377602886181350097496094233419003794028943892748154585518559380468656085148601287448891758665,3169272794910591327533938546768,306416992172789158042163248917842532433,13350953908650712626690862003913479443791649333774780804532225785902833544251474376427838577842295,29856974723800044570458016686971240,1481023845552534834158399017957915971819884,1412918410965138378109430670095694985932200525997808006,1032591779732503129868845514366862865315769911750320149168456906160022503256336744623212721598345295010183,271177440786321753299694849295800605157,233962301564954213651421284744609405414,8458991859568932662710998802996323275246779264821098322873098908166291119821018513830433795823939324911655423]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1767012402131187498682420675980148283347434352895640277733676947612649897607092951051951736518291520228449963011320152305928067185857711279999517560480339247796244083365533135760349986640333728248087826426197895612481292710234889056405092332050453285273885513280417300994134447942508901453237129836328276477151695222338183241614149778762007719981440740614069838409612109752851788348728812372016564102747364349109939786057887148990658516242854716200367296588694618520020840310907624363121099395902546924109271340628852154123760452899598395360881252136020050968426769304574124260550532785339811981718981716253823265264284462324235882575371258943046163822275395374001034732591261412646924659535018414426049912830161687567168882532812461799784709766625654849677928238054152663787011634373056862721178355403038225513642816437991397375203049414831189137960103295485510668157333048772851928736816160505495416952493104608867300121027594271697180047945056440843083520375837937366564793572915855756216815160583138781320017122741595181683928262209104267760284940708635544049114441320334782635392871694449304866446080804811190483468048339309535579626995084075027357691994614076348610873650557756934837307475500613909082832707292553001760525001322465816312109785297298364949299981184609241659961829922015719813453731918813020096981967728755862036064089863789578559660330456369799645031379743836652135765684656782363685943508910239049555489541666264626040060819207480629452452588266160364502297059777845969530757145768295408333216586099930906130370938333947873906833679854428308069205505338281884711298404264658193173568454830753478420591728295840137705611292394085158429610112316192279439106805392401939300352125910901538935375804588745676751137978815029862622568753229480924204311933245147236658522823245854881683677810904220695765817455256240405490320191632148562924068851209983384746870176865331317405294954835323313498929815961427566088927509211328804748625810056268207087067331986064969539777093796699648213535938486404736991030277484814532778703523580338949659204700486765914262891356546774524837027284838476960982687138783107064177745540789247583151702577794959130600973287891064831390046388938497241034694761039709562893873259370618156083762368799669125416085557692359187033576549781727646768994262594020716354167703308242895924122010327709330079197324054900278509097863118032537300259373485811911854624397613930328075348263591427892776208052566449204765193412484628486517109770877535800551109176401505198430152622309760955686708267330117112437337057103806439633932583740092644748579768195464863285725017248460031420429607919638675334001175334256109755709340518546244894662785615883799336626493414756024166413098026378189367414078222410616233086101895679328073384109453804150130077104891553123604848038371691187059148066573945667202470446861798257746852273827332404687742843108269431229948868296377321102410197900651322504930937886068747203319471440649639532270160889742599082590335338759665537407374)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26773998929515800940641452321511944,3169280052597579674625787304672,301056916859746096622607073,1030865046304351353450906727842704768467694653181431605693307729900243387950994690406754982626,73348596419527750458086,4660951428153785574277285599181210716434277622762850841866430373822748769522824653061056317093402228604115687,4660951428153785574277286327726509463349808636603717158929356521340969088186751099081861681441547822339037928,4660951428153785574277286327726514891103991635800377638819278803586649710217282300983301031015798193266989801,568963797548927890291341351984378216906651923699583618702211838085357879592016271859367859265365891717866,4660951428153785574277285902767694716725757372168085521174517975560153667561762027149336400630485804627630827,4660951428153785574277286327726496797596142888276201289834917131024204322069671991713884811294364748365273836,4660955911744365038853854740101119344912540305559263936049757991159358322799102497269416635785988339843308269,4660951427880379233679409837179956635842774797795115193199229150904828902774814177667911831924734355245734638,4660951428153785574277286327719098769638620400096608615888800495238359809168150102983336396065041382042082031,4660955911744365038853854375843281407994482439792503650482848562254654026997439795657107121600079492775254768,2265310340114906588193996901706952060519137232422726065264968074234325827007577376657442183922,18323798727151404693182339237456489919057405200717986843677260280463363876713458508122421023578876,44715231907040337173246,3733735970368301969457898134272,5729372114330977937866232495986910022489581341367347021695442226682626,34400789148326948323602013210516228,446104105512724192085252869,120970133329372788941011891114721450765,27098557114181036642074975015213838,1121691655155714942023288303593576463768338,495762823700328524147364334843068892617209978871536821558748156701765329656595,9024147946090807727622075473611911299459689902508081421076,22068687843956943137421666868927254,5486560503535783591158812091441884316251036439,29938094473203659080596152629402393,25962742190887637160160638316092188,14767376979867085314798589668498206,167497332071614554076065851949775330080,348932653486757012514218377358037031714,33103031852386599208192030580415268,20121952922279871530287079330159400,277024464341477493914402941497944197611574832387093639170714536289468274094332373973703468,1306799945848732230004038913642264288828206,212690515951475500046591039888205814575,30830500683886526202271074499337008,30587587144872526675991032836922162,30841766031476381680105833586780037721079989713887223968532919781713688497645780048691,28559851261625537006045940329487156,34400759436557670040780546606635831,25963197755236404044468907309570872,2009142084206316353665429595411869469875001,29856974723800044570442618154556218,23773307682602680281098817367513705334549093180,34059140911126147426222777531118763326224478483396564109529906697850538650649582115646,28559851264043388645262002928753472,14901702352332299249832578704533185342028164799347489950887444481209396192941419043841629439261896655425712815602447458196269801050053446,25962742186043669632255315518954312,191832214977065573252540195092024044698482881174347,348930787247542048227791371861170953036,426761587546799704031468366,11574627622626413566241890029462239166208865540612387674960,271844407573464186166708255270979115858,957920064176400335405481119195236617869462341480291155,25151990502776707549752960349838166,25962742186043669560208717403036503,20445936680997507036857542363847515,200727545178449032575235703445299698524,126335463052792259988863171783195992694764931034450024376910433731411419565966860747643745,30587141479201287246537743823051618,253903155380969618437501821376838474595,253903155390880392306702568941386439524,126334248766117377986626276640505223877093461189001063091792003341106563435379155528424295,233962301564917944548541147568424262504,1726899723687369973529437032989605174945829577596755409263938871526414977420663657,271177440786321753299694869087009905514,6699930194347812480210642567617067721025742080198709122289771809774443,66502338992068549752119530147614822992599975041901,27098557114181479363932744042617711,41945280904157293627733153740462961,30506011845625926320794541882088306,227086120151329995014496024381972043949332758220763740677903595263981772708820,2220495548453355979454982944214021304273000221205755817949473967361346052718153875283472391125,23853213104339695100575195242535894,25962722369331634527283676212894679,233962301564954213651403263748223278040,85140588793238460924845906466739120728965943565281,100625282376975095561206984605380154038160022135702378663412333305561722771407180440798002158520867823,2015865205591647052364411136091317628068429446899275917414993097274631425255119859,6344158336302794454372449937365992788584297571161826420840833718651080355611433589584559440212031517696841971188444752782745202131638030820112964607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14126320683880478082505415332150955333160273449998483277086691323466805519564146570251084941523565766758560122341174512484824530254888253699133511724242717475142654532947193544070833091295050102380169142732096255380204459418316372709742686613627597454273858073960872823058098651717150195303226824300352942583889415825337380721042184516079627295952681855249663489892484756649237576819232215501465750110689098034868838830418484050434788521682704359056416276248200681858806286366508040097172377731139530497791970233955773415419435448632006820945440135374721930001220631265364875093295386656724597528186706468694493146767203436663910422681965011520158661916080397645629354362182853338147910430512919091772414013380520200059435222591777012565653422517632555933777579869987048232494622043204663542286327256480354605194851940862048911344915359745947091734127229333805009586339819839010200406586005531183126552707276236412461852030895675378658304582159292068833086851670659011028118510808500502195406115107465220611305858841630604123863862815726375706375521635154358163270733992265405725719121480340857316147391695391066259533468661056899921805023327781934025351705305650565934343111002833712399615686302545207271474082995250379940749224100569000523161480294534935756315338656961382814638696980048897076566990875507864739059968905757677806795665684565359975774607732666355482759249949470973701100082018463371837298229030950935864088202376644493217185576194057769696148579115010200329013596824011009346548261911754728297290030880717316115325109641047219561799546760597988589434052278729493828320329063450648639627583294346233963472897588491141669315319708089116739979766195610208521415719503785850665431222127168796771444781035973995688170801712262516413948775358805873687282660310801626491795405319526815581844611167419651412884751347905894526069061228496225567419541128234630052836607835553947831547098520112719478923124144537861875331730722144148961288129504852335958087471281454643370421949050454597073529350793296335562196950361887195801081693753455382167050465060156726268071771919256691739392798667816552980913075555583311684905409348613798881460636517822753744664423037263372040708057717049412671541825700374923616594578398111053032243893932158694961161481439598353317662786958205995632435790355137350522953118757951043310056590369034553103585455031120947893243200785220459361913848355950834892082008318321668095080023429930191108452334378384759778996778582695335487780052967033425134276539863824534798689083441173033649780666453938550891443691224474451986827046087958453715760222004768979410805096318927260329922701939638767570819289063650435016150406852906685269284038707991556567578901017996059524653918654579091698392326746097689809258630167972971680139971228910242295547759035532536957116761422958848098342230188693282746374616467636862445265461802411568443770204897836468120299942299377784432260962158653669232835466349206709785803622335579605368197014345016128957182911476748943967354023274906498112472083952158021824778167554631367541066590265897464001278360795449853138659237630343280745137945351399354054232998135908955772813120464306077399258519832116)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [212690516020836410021160787351937489950,69453588535388801864623025715120699356859421506111454893537133415463217057449078544766607571506273318,3169243775968500065764688534571,289791906777763158809924318839562705965,204715715527662235232439632857025092654,233962301564954213651403263748224850993,7602057936872253351904847348421857446147191783341733026866,233962301555014424677034017337763699765,495762602696165720179994618060212716773787531730976088303911489132266951973944,18323798722674949063855765637908259985594345900939882113333419070844550831139397741664611955743802,233962301564917944548541147577282632763,25962752060549764190503218990455869,290370052970161854091564477485846026588871671232437311,244591987919674398055284643812219460672,244591987771101040273813874835413441609,25962742157029449979516414812232778,28559851264042208053669874430385232,25963197756447100751516811624717394,29856964820279729837040461594139733,281811021314183953288357282199721188438,244591987919674398055266631612733234289,3307929335227231365466130160828,29856964820279139865489271227325629,200727545634010967032489831789606673599,233962301555033768375591555938642795712,107068867971633122527343318207066830716197906067531992282537168,126335402425907008757900293963365107023155007668717826784091020972054459005541679766805763,29856964820278696837386727805328645,1922029796976808777469407530100312333360396,29856905399157844463046439606852880,2236868424042438978005323079379243579342842167386397179456931509132927440600885710333256932626,2221528797427796945896215346076442461740311,26611551483382321892399853842046235,30994037522089836995798518816283938,29856945013238511299404872841338153,37484250253796350409202520289418538,149835152868893077965432551748785181086908699871956870223396404585336372660527284223907909313230904621,8000292136370651325335731982509011898838136516990718097873551904322189865070400109885756854255516189724876078,1034939118742739428058650840419518480385496389097748060276357743525377205417270112617358269743,212690516020800142246590349681066220857,30505942512518736718875538816245051,3169277632975053031883506982205,3169263123504034410500541160766,8478221256761328352615115333258435265056046397065165838772558552478285875574713770647852593290617,227086120151329995014496024381972043949332758220763739468977775649352598003068,126335341613754414747231516630660916220404809656974200144317036473562659393692602946657666,8478221264719592953157817254335329613468281547183318695767617021821657193403233019148447162408323,30506001937267399876005604162706820,1643332912029678093537122084878027135167694210394135942,1034939118256975855127250052259632132433721072501560312162388592680238407539792352586951138696,7716738483852169672025054631319820729435823505,80553483282391540765507806650206743658508930645298321435303314,80553483282391540765507806650206852603277016856835658431765907,60127351070437464000262172141740826316083215498164731853689578941088355996105586777669629903087517070115152698772,40888090232354222197391534161892025451990064059188986359532789336008268029777607248842268608220566458358896369045,7339764534965777765044918206088904848138122953268068991686722013003591839122456360503279378168049986921667990,7339764534965510742219503435271096962412501891865811773164266056197636680865053869733256039296598574916279703,7339764534965510742219503374562695890051695852880703950016509396552770463104993076279986160500020416170007960,895967350459657073024841720527672838141076152911716173028443599784051249342428084590208330795055591824793,29857420399139886651762124353084826,3169272790188116745079097400731,334955235183445788241031447854219472502702604772876176257292610240579731699938160576763585542198194791116052417846684,492563259969023705090147714185141031336213264551260012659669663188989285920698973856332010667767298593353080292613533,492563259969023705090147714185141031336213263999093326869207279021147686218788909898714100939619311638491541943721374,492563259969023705090147714185141031336213264551260012660071495779768648906471399313627038938185600941102598251978143,334955235183445788241031447854219472502702604772876176257292610240579731699938160576763585542198194791120451538099616,492563259969023705090147608256286140369618495548857392569683322602183453180720580256487046046759188073229564585811361,7339764534965510742219503435271096962412501891865811944803766633177188816999920910567884604595380259479723426,492563259969023705090147714197574476511700229848361979345612971666294103012145626945686330262135579809136506763845027,60127351070437464000262172143258603087997463669089193991695770984101901727481821530380699660172769232976760380836,7339764534965510742219503374562694080358468425632627356568800800601975096620560871448746800254621346816957861,492563259969041624688623369795977914692988474973609106540229343017776306698244182611421058894704791762534010684808614,492563259969023705090147608255788817148038239285582661922038101602432339926011240845626983785933567386929243690737063,40888090232354222197391534161892025451990064059188986359532789334546632544408071743055439452963015437256287690152,3307908781126934531351048035753,33184131783868959159153752777825706,3307929335227231365467203902891,25962742157029449907472015451135404,669741501052793603087434263608826733370797,60127351070437464000262172143258603087997463736492354279961334803712947139084412969872755286835332492500840586670,29856964820279729855037263085739439,60127351070437464000262172141740848551783845703014322127588764210147745722957416770888805428592238796991306505648,25962742176372263093370275501612465,60127351070437464000262159210972429244338195257428879723492181722637645550614164005532503944171637920732159253938,28559851264042208053661078337363379,454392566466266553353252288157779801849350564436474561469510874622199575819821758648518892834113035021105731129679284,28559851264043388645290591843032501,23417018429817574859929215950000493104684178870,200727545178449032575217684648743706039,3479275619725248328994404160306048305324989881,5659071313056837047311782991421086362789318178447078686742114354098580371812964327028940226141375884473346051926766230970,204452714701770812607136345357172183822361513727763364092976851029349453753765205743730221506441361808669608350050222981238595003,291109219538546921698188740408484657899480504054273308545993949883041026957847372653509923812817102645736917129466730111593192892,1287211731688925273599216377685689891085294655686057405,1508504272357963303311556145411681954043505105031414871367460787442759458828075867880439429531575591280149167300102189091088557514174,7602010046388251346548968652300633465540619957452421668287,12357666999156435380728267943212498567524393820417350626242238769626779111286440153047200547944561334089774150339227622151407801492151745,60127351070437464000262159210911720841456141223962647342471060574998985661798021167607341138821561160205603020228,8117961297425506150282801121962150571137932741,34059140911126920421813619279466489213123760166718807321679465729921624235535852379590,1508504272357963303311556145411681954043505105031414871367460787442759458828075867880439563325154423165630883447929018637168528170439,1073202298179179419056062973712391714389345771375260692044662947539117471707119835242203329259960469259202229622587149887403702274377996489039304,492563259969023705090147714185141031336213264551260012659669638669060632066477240122779576262820360693527125354978762,3560993287111223818216347796338343894604273211811773138006317879923460675454169659470183735687973694664466952045411278287,362233777773610000429938653224065441232,6770976878199973007340018274751004604240515298194804213486773887607448932823376053243861827773752195766394322,3560993287111223818216347796338343894604273211811773138006317879923460675454169659470183735687973694664466971836620578259,8578357880239132985911398966698203122592748885928296539525744423438923810746878210895636978572756,6969853816980220517797057115738098156483011480228276784809122610650589,29856964820279730287382827313307103,30506011840787271275027462660726241,26044921722148217114323650976194023,30506011840787566422932644429536744,48253119771932963200052945313423386369840204532565477675036260917509592442033295082485294483921099758071300857332,1780225902381803163244780869044619367339159365827181925067017392601187278323385067964665071289259990123609592620984388787231925575167]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 185861722406108317816615354184528009562674020333643314856178852038373395006273719733864830139882284070179661270855760057422260768590172103727923857849126758764416625898580559080252087903933170970168750120014916007529964423397170437064343147879184350941497001125210885336064693638996066486413304043282750455898337151448173210301442071123299843448463825429850533497393028169244512330296897500846999691498109739385761014883456418456608245217238120670139929826895628960760015874586822091509635303937095941262811944203815181755725585606378396291710482359288521682439982305441910559746946354483441599767164999758504138051477340988277206788308136302644727766081673866953740010646972557742034680925413436407772842903499905532623608905314092815723054405935641687854651668229653565708899319159139786443470174357940873819514194571169320578877783774505554755187576972543524806846903227419679140335158333641851543908708886565461315868183267143707843024695411458872764501608420491979121992350043839739115107765583390998753792218989021236561685443761615072684003750888498497199189477695108594934563278991516168514493850892253280394118254948008620094840760375674217030273148108008034094821446157220273748436244651516608448258720285282106307943631053541361259628528011946088566214127917896347619878527762879004277593617328792458295684285748463458999650921506098542216609686260058233523253449595845853224608921248333183979861619907561198443672491732877622543830163261910405747967854655583810133124621812122488427087933701849639017443550950831004036475907476079887254650970405133926214146445658382944001938031118902005706785944199942797259408344402012441516362739402654296995152466231474379097815178426100256478343172357796817792547905238455154536779249433772102803192004183055481265669140442499577682593325568869281002362550629038788305221416652262320289714937101378901548475476468929783019972774030903260298783260467555490583076668047622170780039703627206804931361515662901208993595316763267708929786326519173610614519320356681812541077428816979499444379939577125583541930191083812836128251872827964161654697506499149756933756362610657347306358576692745765746217014415286130293884095844149024593178295879463825197161150529729249680253717422501692292910899864445777091354820171509425120115781616773286234465571719949009089572001221600861673662768665761281172703991702585125214544140541637328420172135873351973830977362517121970515283400698020213721551679431201927998561690705175843037854415989206816573747916897146236732935283269067903551599117084935712977870436704588524248147402740756093923390060129346430560897858527623750709521363165249228889854808567061525795825207210491030834453306017940087246458013788620815500688671810887929774158046096634800315663807927323670246725797315420267233771838984006169143737486204940764276838650560769649298482187906617550405473826668935238449906143096094313939535721823894770836268621992215241346774351564934957701549026651384404165717571320934994986960098291824930445145392390495560005075544237190500884178834471884128528699269501171515657507899098967139131348337398358665769645627582690528571332352582308434699522280633336809068728767752723852375108322570609149615169994402658951700608613400644383265537257461055345519983207223033092841519836353249634786812789982440924731706717260820164482518108535886231983514030859779646345311713790136015236251127725253677894933573518152733466940147392520)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [43893620448823244052956347889720860,5397655544949553005479548591728,2269384411885383645525425640735846380138235462653738287964741338145851203912473956231873928821,4039057873257399441090425069367519420518164558256011286385991778088308049139572344,33089229345347363050157323000492557175041696528683439727072385518835073046144852270713,568963797281905064874991819243955009055428777675523864052515760665807237969535369883149869030100508450429,289791906777763158809924283651164085908,29856905399157844589162622336016022,1034939118256975826175804463262601823327087284088386400710661339401328674673749498041859153559,8478221262729571439977891753949245398144838870663084149448930043023163483477233667307718999907992,7339764534965510742219503435271096962412434488705523458548615053458568527762678674023879384625127682717359809,568963797281905064874991819243955009055428777675523864052515760665807237726057320537911623455545948741323,184143587934321692298773943531699457280701306766530136570040973141280514334735685185296148365450616934732815162816814699706949348,24285243679826781287929110803345362349256759537339559868800396812769009025931706998507,5560009608957448897237484927114447959865762219259595880841268743615412189666757848946406058038292817886945173,312791155447520761115500572641864362374414615267285922055051958623134538210924945744392911116993089730096382179647389,69453588535388801864623024810053101691339332952013370925990600421804526090491147954504551247202328481,492563259969023705090147714197574476511700229848361979346617406023670587351246288187609294508499708279554572036448163,69453588535388801864623024810053101691339332952013370925990600421804526090491147954504551247202328487,4660951427333366291455932983246479434182072548364200109145818651874862047002342077294845649525015976544935848,4660951427333366291455932983246479434182072548364200109145818651874862045672789562956271349894425760244015017,568963797281905064874991819243955009055428777876489271135964190902693120971925967898508358174965890129834,5070913132336810586925625679787,8478221262729571477041311192559259794231767204967398779576465525335347462075801435965600519266220,8478221262730178590712906577646868154511821716849828942150785393339723047554986349580488334745517,3383856754287989519382891906895461036604365299694429621018190246322094,1034939118256975855127912619908924026557314809064338906605823899141566764649087954912435871663,9321351819491236721272348623527831230733213371863138108276582855273190755716287818078127388224538707805446064,1034939118256975826176356616450318402005401961890876106256672764937674516868448740531568222129,1034939118864126582905730740199418179566974432766137367631800174098595589935671227187200106418,4660951427333366291455932983246479434182072546717891837603204249057348562631608908184825009087827980379594675,4660951427333366291455932983246479434182072548364200109145818651874862045672708433317856743212729971238870964,568963797281905064874991819243955009055428777675523864052515760665807237726136548700425887793139492691893,4660951427333366291455932983246479434182072546717892033762633479891122432499460396727335751250227503300714422,4660951427333366291455932983246479434182072546717891837603204249057348562631608908184825008997736196354449335,4660951427333366291455932983246479434182072548364200109211676473414705890904698654282470836461751509759139768,80569065710900908415812198325244663866529596230297722736605053574259230367650063139474130699324157010407894130617,9853439018090629118944961558037009452671098622244611231440726496749442455045808443640107800311925801499074490,9780047062378946830573415289387342670565608542591226235481123653889060923010976929781867206612401779529326523,9486479239532217677087230214788675542143648223977686251642712282447534794871650874348904831814305691650334652,84176427118043977244700486295338234778186587345400893223340963067743437428338270037438584592669404591822274142141,38182514092714936659607002998755159524819538302712967724130164267130731283982379213327435443192227594168176844734,1191613656427127228818423916287222409062406741049545896789576559985748199655836485897408245217369151086527,38182514092714936659607002998755159524819538302712967724130164267130731283982379213327435443192227594168176844736,184143587934321692298773943531699457280701306766530135664973240654633723001474104600186274143709790981467276728437836951507279809,4660951427333366291455932983246479434182072548364200109145818651874862045008175634392083128896539648436838338,126335341584103494185370234507222262061921811410017083173059737702433652870076944877723587,69453588535388801864623024810053101691336520712344229724446323616410470176908390419686580934720724932,3712417660000605529616655538802434147855967479143522222320390190022682505119891623272409972502370169394589250387093594053,3383856754287989519382891906895461036604335589133486771891592667340742,2562385145426090075058180657691052169849419020499555341578661045780903185176277029691261727619529788013712441079356301255,27720554531127210142784650501287616811862960584622831950255385669437398984,568963797281905064874991819243955009055428777876489271135964190902693120809577559386466447403595142897609,568963797281905064874991819243955009055428777876489271135964190902693120485138233890553984958032666271690,3383856754287989519382891906895461036604365298485503765374764052651979,4660951427333366291474336068069373199961040607755692150885331060633295664293832869981882264035343698206236620,6752628889272052435247131707588587908714142756889095152189420792515034349996731259693055286487996559236636621,568963797281905064874991819243955009055428777675523905957421457036121159921210686595536504540271787220942,568963797281905064874991819243955009055428777675523905957421457036121160245729240253963231323427807797199,568963797281905064874991819243955009055428777876489271135964190902693120403988792062834209899869257179088,4660951427333366291455932983246479434182072548364200109187731230588676377493011790788558372622842947522633681,568963797281905064874991819243955009055428777876489271135964190902693120403988790853908390285240082472914,79967838809710807109472491292466593587521421497777192849704008040192174701354832975322200176497611887724560752595,4660951427333366291471352067860993967231004246455432786763289473295704457072981261942342053070068516711931860,69453588535388801864623024810053101691336520712344226801443048954604633769548397131691336792711208917,568963797281905064874991819243955009055428777675523864052515760665807237644987105663780293120346908893142,568963797281905064874991819243955009055428777675523929902664283065634571770382985819117498583070571339735,6752628889272052435247131707588587908714142756889095152189418965548784705573961012520871517953536759271890904,568963797281905064874991819243955009055428777675523905957421457036121159921289914758050768877865331171289,4660951427333366291455932983246479434182072546717892033762625806873678415931716122200954806594892806903406554,126335341598933027324855043616443830139292757451755642107115044276512088640679722352746459,568963797281905064874991819243955009055428777675523929902665219713271781310969283082364289622731997159388,69453588535388801864623024810053101691336520712344221686098115315650297564075667606949302990473895901,69453588535388801864623024810053101691336520712350216765903649660214891492597450158812263868839075806,568963797281905064874991819243955009055428777675572975754321982872418361550763807545576551071293607354335,4660951427333366291455932983246479434182072546717892033762633479891122432499622646100644650330576882118008800,138898966006804059094959319395614830167773134926455389541485344872246768536997925758939678114882625505,568963797281905064874991819243955009055428777675523929902664283065634571689312772153911987862500706197474,568963797281905064874991819243955009055428777675523929902664283065634572013781804583251826712636779765731,568963797515553091360557432628115467855683712476511758519425762027891918406454340013443236112319784263652,4660951427333366291455932983246479434182072546717891494318209111374292895440600351449106307287270716105400293,184143587934321692298773943531699457280701306766530135664973240654633723001474104600320067722541676463183424555267383031477936102,568963797281905064874991819243955009055428777675523864052515760665807237726116744078386974816135914037223,1508504272357993571440642829092387778516905257469715116895398006290786616761615654712899629743561430081122673990810558810467663454184,1508504272357963303311556145411681954043505105031414871367460787307956434483208023495652773716989685294228751849807146436820637687785,568963797281905064874991819243955009055428777876489271135964190902693120403988788435318737177845275140074,568963797281905064874991819243955009055428777876489271139618970846638381443676791776893249021068007546859,131006139914450612677742062220750941697918184982331627446858269963271175745498026762964273590937634574558283138812698120366151742610196242412,312791155447520761115500568565802266827321657775824626655140990123663172398171784338439121370265677783103444485251053,20991059111330529894876615947805099375406440615932357358306779076360337423255698060283430912233811400070425686633130378764270,568963797281905064874991819243955009055428777675523864052515760665807238050575874196338350238701969317871,568963797281905064874991819243955009055428777675523905957421457036121160245818384026787988727648749723632,9633263150955582253830322752088009106354628383284456243561917968168297858941313902065386019339463322591404017,568963797281905064874991819243955009055428777876489271135964190902693120728457824492174048750005330747378,27720554531127210142784650501287616811863690771174395113137117536473686003,568963797281905064874991819243955009055428777675523929902664283065634572013771901062937543670437586771956,4660951427333366291455932983246479434182072548364200109145826324892306063570329730832950099924381442255200245,568963797281905064874991819243955009055428777675572975751398979597756555714356437880144075123765767413750,568963797281905064874991819243955009055428777675523905957422393683758369461796983858783295595326644264951,4660951427333366291455932983246479434182072548364200109145826324892306063570329740736470414171394844429230072,369107605638843340916761402738284385780815623169969964398358015690995441344511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 358814255484609556437548751207387821772406755080300138827635811592208074161606441538053824048461382557615871406400162618859889772300824324404321290852966099495102505546960441546680158224463223680716231374098868762171636083759209372537427891162669395242096377161034022762701228008176386648504610956111939170868414926078881493652358803666450300512887276186531524814687212624306443938203033094372404501093884524377288752239645635821570941399835197548463908178397988145220469332959088023099952649922186993293759299892305700322482643393136803473116012278788500092275312188632597983761655145474291523668676344979065846180888576522747702008092317149470460878916772915759595085402216164340462068704970044550421789323660466310014074225905507385507416409815603311665866312949393473158528856919704438723004595634914573965549968098436053099234463764152439491528735642317996729974300896533009236817442509442317695021251458847891789628035134445388577598991633249179850860238019519127284612000287845764417181523688582289120066506478663969615845404921425622063079150095877270728895069721786852118530275613546760240263009747175317848496201812556277902400794431850686170791706348428141889169406638098224119522079587604309688953299589818093673681438979159361544162760248604744830702394668272692471227801846609412652055499597434970032577307064374322950923692579773020484900783825884965024905574362101933093743293682392491734128763199204489274186779707859169863184376775235064088674554063674981738703688409410216376590049668981275798014835952398166805203291160562298123825345144947405805303577330236404583358684316243379750122624834546293888417093341582653807105285294903382799339878341564176706084301832029343293879148788081230446697627523510010182583576659866863691629038084082414006141393086837942380435203559763906583524184650399172493186732462226978034682567291997758513897497259259864078391354181817067986003884404124206911804721039705517458439726455990015439568488182130146727972130680149898929389116161345792542555821489989387210326868060467653655647796955873677723611522209938174036385670370884780360071447719807335565184583580375196885879163615913661911479832992768785392712491645620029089150076670847409155718505692742890711497305268950520470103457298602402133517087482253087900937657348217729044965296130041793638897386048936485218098006843416040474431235218046615545601258031485167636171205908476044315462950166600461497506112380823975849073745656949649984089288931453113099982701640383504678228436280596764370796373042329859051985257677305785647047103847075224451488196682174374474552969635860078171001672660034171043435818581013200676381734832333879924284391755007859538826759189692628478402618171061722750548788000295110429053719447542441689875819158591512151283292869329372133861894310599825892564247976067477593095358370833282370748239139613884038558702526191466004475713304493542094069548866974033440933914480306725717314695978271411338320230097575185138263802363069613884712392498454271381535994196784200514568090233192238733454315375104178623662537457389605015423360722065097682431156103487528374500304804094601686172828732047106297300081606216051532362826651202823923394907075655801519755920745187492383387483537112433750490333247349227253663132)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [119213642721930911024447260217141929322055034515684674473061742483481238047241985239446853953469390864,434691563368069313747112768107707994946810694801241838135536850576594320734151569759543913047848351399471062408339805,109644420801009212987688254911472224349743546098758562641035025028591173261561911625918553766251045222,3722383904491655605069842744588532136749879823863599607558234089707251151830222234134536813706424826665260030218775667050,109644420801005234037524289249604029373592673769919338541725256378963696677091452364943265030907994494,898207095201834877235398977534565901923293363159729334565066710078516786860385943221683766090294559351187,109644420801005234037524289249604029373592673451148292324036398911432077484580045267061953137016414685,112328805427095185122409474118676247819926305792543446675169395557933620137727728281677608417397064798645165923870178810644031825195944307623108492239359]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 419127517225893738576118594726067878440330277871787137579806616796723991377230433448033359239831251732264826057786857915045595481769919915716034371531616330990410192389199348870889453713500517648875998859549422402903064422939383475666547440335029947576341927249541919927812525535008096417459391884047859348787758114619463440524683544079801954299751492282072823126867118078199956967858667832780000956807943294908327560028175309403316949601046193014660126518338228690626261943960236721226267718708613970393632060314693023919375170556326258075653907682040898887773995194303360429240336364512095630551855457685931003787592839089167520208116119584536730336347884668134682327306961796839631816397747925294472460311124747278339959125356779607935607488570662612873179358790437675829682508645776952681640432653665445287994819453509495379818424528424755849893576626505499140118688004690046872905517751774980003370451882200030407335482700435253658117831478583467587193465887104973447083167309660125013598266909407915947140903697338449388142150476948612482874084902498784928075827117615279747845816758421576960167887868600015491193174560195267962602619488937134545907012819967847954610103104907092021995933033193698453363325646363077966492185074726869949108400576456578897915354411560172430667874177783167985444898094477538365906319037294775374633851953728657077902540792148047227211706039615233284782944799562621996877084246997594835947773609550679915811578200299880236856351703872387641036194702251441551861785023541781392238204901394912223729674910016416737663546344316443715475439632018485655695093351969638758740114976850912992116032082085919806275254098838066299355269021769683094325136429034537178331686395257436186852544284537474796847074782791459890981845840343955763013485307900720665851923230066310030085991873053420336508421079485155038523211687292401213973001407425290306814950200769929257602272005577387969839307272500705955705051831133767179360794434038302249700148716490470164371164521615957090973040642660671053442811262037642414291588873634243948419661404918522765502348785904900851721239475477793201475033279655544788100974469119583716254312991870717720991424603469560764986385356451282453391648693474158286635325558881851465460034068694340826213246504758748356635326533062957697077000044820493777091176524685172986110476977836742705150972434032649049186081185237982142160909260377655699546999054620021251309794656723577284536566049805309917844055801036719951318124769367193905616959047605705474351770627384496573527377189115497495430280435793118068395347882826584102056960097946864680705811792532770520972929255520770072959788892375686071435885732215998612023903998880738172393837335544228625680739397915378639179934328833816689655306908194890204925227078828157847078452)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [354257435183452831489111598496355951178,85374297415168511592133692927230340410843625838184036937671247,4660951427333366291455932983246484862157407995008211924642103706791953149572003851645766731819488957308183133,24169472802397664203559120478571864210622933526863569704880016173216071367010091503108320939247751397201923097164897104648425601971102303,20991059115025369871278430526404312178433149039736107925470264222711495136232585685627937149234624873665619565881028260242070,38182514092714936659607002998755159524819538302716262951432646944099953790897199855827643673232126793707373568667,233962301564954213651421260540050711197,568963797281905064874991819243955009055428777675523864052515760665807237644987106872706112734976083600052,15991860620634469833474886982652521239292600623853940927649709669945866926738700057280221171536313418267899928629423555795534318466605771,131005322204237576875826274161889453992284984310611484576872506465231202409745811257890837922756833459328612582728210040273125965450908377855,238297292897618857524914845565744060863444218394964054053839402430413380109757441779283060733757884525861948752317036632630993668,6752628889272052435247131707588587908714142756889095201259212942357831381651037897985820274653051187137454872,8478221256761328352636827343895848920339210314255695446010402346345793768669429582506936366113585,38182514092714936659607002998755159524820973919879579732116304491096642211870379742322375676411844259714500240178,38182514092714936659712933345858772716523670441929310315995635917763776983841213653682481705853083270230413779763,4660951427333366291468863933798415265742246111743163582930069863804953171610624998935544437438272497617314612,38182514092714936659712933345858772716523670441929310717828226697126762756266670948710752124155431019748373144374,312791155447520761116368349969275066093761908260284918337364460283844521652780715341610013056520145210012294084404023,38182514092714936659607002998755159524820973919879579732116304491096642211870379742322375676411844264113620493113,38182514092714936659607004490967806121754668039309220329655049111931037005447613808717860697742563146714706977594,38182514092714936659712933345858772716523118275248456367160820076937283659573216494280833174657221459048910660412,568963797548927890291341122226637589114987929569395726437726965438635639304974679220008215647789946872637,568963797281905064876570304418751863493926527312177203981770159483477381902483909196669344196377941484350,38182514092714936659712933345858772716523118275248456367160820076937283659573216494280833174657221459047300047679,38182514092714936659712945779303948203488967543895996259304113222580868430494303008002076074134299053656885011264,4660951427333366291468366610576830486019107342578784499309947593621420170427246853461438446664718778919658306,568963797281905064876509596017679502687887542204354056225110514617259621841690455926790547618219195212611,69453588535388801864808300295126892417954017856359068447959398534500870363706437857333486412745515844,35534320707622039927461657900036533636710569002118125149709780796947982391897027309455131540817353963733117653538820656833349,568963797281905064876509596015869809460460294127760608516514563821893137409485624687430302219149842162502,38182514110634535135368544182742129491734092791023190875675464704784554529049968742730708643346252451160805974855,38182514092714936659708859273906103744351133550552492564156945182006939097890739232598397422521460872547437486920,38182514092714936659607003993644584541498404764578572684434049360817782296108202948655599872121876846393811903305,4660951427333366291455932983246479434182247792954050260268102113937835212967959239367289080961854876363629386,171958756270287829985512918550243847483488465270900002657114436432625315355315779153552822909499596141855227807015735505721598795,171958756240019700898829237844419374083336026970654474719895453602443036947684561906696796337754809247933086803603361858695832396,4660951427333366291468865451575187179990484439365589854685932488396096150436817202060928185253694883305202509,15991860620634469833474886982652521239292600623853940988387757135543880989566419041448622353878552763222257453013799362479371702891553614,312791155447520761116368349969275066093757384910835354560785872439628103527128147760837517047540324950641993932972879,4660951427333366291468863933820650966372450961333437482115338923194680023440618218111069942159999373771121488,4660951427333366291455933104692940638667971909658652364411703774434618864045014936646780171482362588067636049,568963797281905064876509596017679502687887542204354098130747140342884299003990860774582800122122069975891,38182514092714936659712945779303948203488967543895997263738470599065207531155544930966322438262769471722157613908,568963797281905064876570304418751863426523367023862588330767420415324279527288199820014672725485742564181,38182514092714936659607002998755159524819538316199527294122609253517771272770800260041920974079906728441433662298,38182514092714936659712933345858772716523118275248456769017942759038108866815451172578352396013777593980319540059,4660951429520817277266666473302850830660185968623968918228225340809121297362984932546528399367994154848199517,817862572552187281997916993603999617067209711519488603738764387166,976598161178123212740091579373369649034872741205549697631208081455359370197051055481489364943543080166240,4660951427333366291455932983246479434182072546717892033804538385587492746421168742546298983412225250219369322,38182514092714936659607002998755159524820973919879579732116304491096642211869715128324483218475392367179207910252,312791155447520761115500568565802266827333418351667003725669851070065409720846540502513560682436064962507010732041099,9119519460974340256434405334603630929356939005321717653189731027622182468729595799730962316463232830014596006,41070664446240071330233353553490292699958900906271747659588224381059475566875126534754641140633349580877476641067987837756351,74707103424297420679000054756144175524696702688382897010722263162428572289561551948179377518565549656913265927110,612000591251862389800844210087105102406163879610205453072942320943613393884725005988572107788808854511956195199263743]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4359698129097285476918083128238449099681874267111792128416723414618863760647550763114671865414769213471684154415821701242337142130091042805716905578618659308289769054096636949090942106563568892914071247519157710476013304394123209679119146583121558946136390144496642290367636523140338005442089078550904625545577509015931981594499102101914853896158517254497828952487818525970676197858542304685096116692042086299936688270145725959184639024710512077274528950439400623675833953727810447760196419879962474743699340072547603133836320591834751052945079323476350557688706194281812011959999947800075298971982587413568947784918231451746449804487076182565579829381715838423707299533019502086776735196602619351052720772424809796400223095963628438372124554724833545392980707543251972269007819223186767758477568929552776956863854496924193853928402095879693731445894112433257137866145408159789694768830457869170990384161742399937151548500779875985362539987734066842216212653561428337987531480048081574820575553049253358311685563790157785774256602722354056775830383200841810234900231204051742667018493584836650988597161831196950668431785514211961592414826551849605187730399414384441951216772584872753372750296542177748799062724255924745950185261673314508114792768422913613928125376929885541106021678815054706403083595909346355679439142590760913871615567674389984287909073893917833709313927505836244398786782672585457948334745001166120989676223609671193025069523247165341212897324708449856286226043570322598730778232061578799286083523431505805765992383718845186876608639284403336457949154122017441012383102079373947221648918833635791809456788163741750264086199435142535789434272185938574770693226614907219619329105520887464622039907454676859080647883957227529522833713281135523155114721922122753221054817964626221636924317379354961114756442018456846724236981715310851148545285007686886559444080514554472373813131499645260840085007380661345090188429696321583830690992720435076539668105132939859556332472532380780208466032554552399910837797647928274480504591451450120385626981472525786256372162143665443417239242317479242675900900076269923186650052787010316675483857687780170052063927364403168862650862844973214615761853552150752543062753845907665035426524442375426557415721298067468876764727388356940736347335660396675196745639247690825657256602713148860809563905976365325154946767063745324438389735068262940347825756050211777711104104803428545460636739007637794835549011049166748387760744574364176994508761650312586804503513699215000231422033532174102801834917853933567920453538228304541823915027779454009601855237393905954307062882390248324653134338561245338344676834286535100615677211979663179948602080095989465137057080253796616717285198619694480479126055234899306380167124063737756944684475233918305430510788240383496069088138002008015304433929744702754123949693562706045187924867321576380643197305562768723127921897960182042763908478806484505016744956996130316486061005263540642142162350431347604827254933730705652951643215925836300577209922136743644784127041844003379603355207476)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69453588535388801864623026619746396513518768634871069804634632599116032244357014383024042714742236362,69453588535388801864823121682328359064940136866795300409969350323933349222809184266068659411452273868,4660951427333366291455933104692940638115805228802895650724304231092990009253010881393650176223993710193517782,38182514092714936659607004490967806117231318589753671675686416672325742845398283828132227743027032321874953610456,4660951427333366291474336067884097715108159707168101108506495394628539404628731340289741463899236703011972313,29857420399141067405472844320515291,312791155447520761116368451824058004391384504725796156672683408567699406596053606605269353459100937801136004843807965,4660951427333366291455932983246479434182072548364200109145826324892306063570654249386608526579087212760114398,14185323849531036225684297069436656304419318163017358392366650961146082513771103502929086195541355,568963797281905064874991834068962480238745755469397724106736904681256769604036694857313864528362534446445,1845473536943473257241503961583462733710418352909231259984908821796995465838241134,568963797281905064874991819243955561222132671299509130328519876373894439009511847321075004832034838390127,1073195599497114229766768837934198407104798587918146725413472480730613956305605762012924684136966410152757540356548703600287499606812981018600822,4660951429520817277266666473302850830660185968622763592083413744846143074082136053726045055709118304331343223,4660951427333366291468865451575188989683711858385741730857116895169386243742992116088282163384141298205304188,69453588567984361607829726834306346327513174996249159523971400038682120082027320633339453382450062718,568963797281905064876509596017679502687879314279293488725683392908967999796147323794466088608154224010624,4660951427333366291468863933820650966372450961333035526912942206952585846271730182972059948398711099921376680,1952131423417323948973189098526157653959519307703499809398677456871130220972563726132361033708160964687014188225516107718989954786729,8478221256761328352615116106307969036399249556654378870423098416314035109421418652082477381821868,35534320707622039927461657900036501040653563549011034425906707878192709965681455904659139943094643607765898217784737431397805,568963797281905064874991819243955009055428777675548455817629200623008706029504994890055473416511374337456,6459061066425590304586362982292903462872174594265352748604571602736689374819830587770347109412329566498825651,69453588567984361607829726834306346319285249935681660096849691747060074538895188308880443317478860213,568963797548927890291341122226637589047584767473104159521431023016552438898676131201232647149553665025478,38182514126314935781598971956506944065364132560861088750621146375478280858060638642069485611360607671894547736059,568963797782551472345190662488593088159879530007774966653824544347399978378355569577381105147942617064959]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3721897814020183537967770180528532823294291498609027884647842035829563865387740369524016656713253002519983841434983558910147314676573496478030757337750635445080956944530625615846606204957916369469742029274373837137291692517761966261649601489865242289976539633773295336860358089930939783667026610451945242709539692656844401217289096605376420610410984532355784141995376663442338480257105532608487149395635390695619041453865801921634587609477592409947304809708164175513445682305930649983165118455475059507486732018919738521778670346797074249391114395160361429744455080279757674844771289224824979919544508200192166375124114103197661691984865523791086854428956656610409430905421992360702460952126941053343838066250809666606754976247662340698001385455122874382704931542859728077850490847749119067641264025389337776881931676193829963244078762184291241782369016633541557651531146168902920454287031376704095669602363523441459046537114327913027204740432689226579712163718741274821452512852472853294641861812890578083021603891521459147125835180301271839692066144988545003906202527727394880757198562157437562611649903906870264466020833171034766595240126018579225806667592478584076837449155006898759151172344713931379819286921442400642177140270259943158175846319358681029862424991941683398823309103616384204470731728169006791525030713787762182154634888789100059847183819416094368327221778380260033662742147071222421847995117146338038390077159553104061499399907851867331825625803465478996516398174156099667024118266398457280166401313468478737154953162363465737605723842398607913527740255958336563478519266384100283184628743124234427651277470117439282229731362738707976237877724264931582793516786714958985281589809183365157786812187208820061245872542056644042949677625028600673678584900172960486000046219100586724402703428451357667759633007764629342609353416953198858269476684812360449415064537952699937365954555472213863144249153427035963862587111499904131753435959703111361072234310740694262881555142547482203092945909771815013603800145793659510251949052739003978253196376867453396451666406877435250824152315912246817932062191963101141707168411480376193719728361902895751611732767575579699555604115644778672027503284053578241872165182564028638016553381096114853423718685355100415957533204245649384095802995048563756450200954035068405416368539182584891597188987281586944173095354798716935786178153998157269634920699354370585201430231103344170615741686586588232003564795500148434982311326326755158404758551660278293385230930625429936980383577219835343774426488132660839462879679395821799152140113705762398354279251385018031343121739431840810387677298291369778988401886951083865535174731763150315201797019745194433354671462575262881222950637159598435485758422081164939457471134634806300870567625960504391821739606442463454596709039136215419932776441982855244200421966548226798838736902432241854086806098801540675457332252080987904517767752693040444901)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221260740278516580777201453411415928375236289265148541208179954870354497193587208912910788392,1236025866070996908503142139156776078288682,568963797281905064876570304418751863426523367023862588330767420529661149303952384686319234790902594643755,976598161178058024604909687092298878373048405365002863766038129460624781268972848939768986679882763314988,8000292136371185358768324737696205264800737461001164834424278965996406764663804342430825912982555996043978541,536890516939992133036663823311822132527444084441468357707927419595281145772423565845743447622422508372165908200793902,454392566466266553353252288157779801849350564436474561469510997278717181619900175065251075891897561848786624782116658,20991059111330529894876615947805099375407229854816220058580987988579472283652900623376073771698585113273081885205488507922228,29089025011916364443959331734099616804619655565791510504619067679493820814179375217197639249726304263410882398020133894334261,312791155447520761116535329886306288883780654383705357838180559933103793414887577896668417812876139346910898825570103,11539956786120633464940209081724792934323288215685095902987775804738902137613537178889307725957649727420994087546018063630114135210043193,36672854840491326939714692990674749,20991059111330529894957252500624134448700795725645393293537529716489022882997297033405870657402842211680309681659823549163326,4660951427333366291471351399964804410606825818882009460923964535743404400079481313625305231699168796327651135,38182514092714936659607004490967806121754668039314157245061523794805070798487138416987412037351921826528046982976,4660951427333366291468863933813240272661262724825926983872386180849987458283361885765508987201354159095916354,312791155447520761115500568565802266827333418351653518815822726392185741197189506038710035058295500229952578896635716,568963797281905064874991834068962480238745752656863803839567757691167110542150932157351605812591046272837,568963797281905064874991834068962480238745755469103472988806668818258623905223933528509365062075567679302,69453588596502865276512532042064585966889973808290923077449476743437960303988139013503505199974688584,4660951427333366291455932983246479434182072546718293817313555535168451390489812805561169076878674490202105675,38182514126312748330613161223016895104661365635675689179776085342972793988183394525724281472026709405591849248590,38182514092714936659712933345798064313641505980521529486821174339560190880796925830845622427255964534749685458773,358910707318681047050556537582119167830,6752628889272052435247131707588587908714142756889095152189418964745957878426858668569358484985691750023669592,38182514128555500742798569796900328326416048465447691156324841149341452591069829043262988834400389971153860536157,69453588535388801864623024810053101691339332952013370925589187021523498299945741495501293336855160674,568963797548927890291341122226637589047584770285343828662632165863608711300038289294720546183940742948718,4660951427333366291455932983246479434182261272927383835626918870939760183465248885629788175649115575790184432,312791155722769714178116600463494206894721201560751961524079381360997817538953552177890205288987654013345609132648436,38182514108394790393190727538557356860113811410702525201702690722790856861660901259121556993649444179836129093623,35038528731031006852225994197137109790019811276403840092634748432058465905096651233683751161393353556214773631934089285183487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2428559522025206732431401809921429772655277971005600665712414865540146223968547806385192835875743687920535481013877101900383026430402795106762578420284164591407452058412177977552303613402422499115799439304294062108864234414863025326777461228568858661296797273848931215451292281190396346169781564969373701549281319865796147944196201331577646380284275825993227311955099882624000065736807130481515331305476486045986463143351837238897945947322703914707127570564467855023499410142583726171722660180369037129948562386020122048190365802105119610767889243038271148789801573319485655826624854895275764647267114719832131643805029062916755697980802572226054620537199077050545288486533057265055216539186502499751874953680934202324308893775939943279193101481357662787032913782646918856074878648780130204789221978087739005270300995523668444785355241062257747760361900001259950724832538625024159518686937212222729616599146043767374829690131656246289992084463239426455066675548846386302090810538069181127244428790580025866719384589577496852732538766371224974417801085758729716770209352735597153471580046621418484875768759958456920929086596781144381679777678569366478863274580295119760818790060065759663666411071807005986972281762182032850952598083038805035817932305646587773754854500767950170329424994673203776101461324402171858665901193065328475884455413991631935788195984676967852261301274213351148373358123490162849994025946841826183535550267291166175154966313416631358927359726816771233074196385247010047523699678884977990044962897088967283417994905951745421856295469795492315939614930616059471516000150409216215076768527881819008635901743108202460082950569231333241543519393617534589069522547028361248121972168990322853818591159253090025183049035712636187388128852682647623181588743554594732808000440005963017640341936194963346544656267786663107845525311052837547678133606872313779975232047599406330713181094046682851702638363896189655290099013846959241957536224837699831927200409026691215526597996085751859005275423255615454614227895606031963824119153576097207816033142696585472458459797491510313880304648485597657727956852463705763368653195041299853885386291475545410140199021080087637757910394637484587266294289914520454205469344765567302058264792392574883273032937692683834442520282146150472457584075057774171623467958424289889405396614713972925717862544486611203151817541041410584968263051634206694565357673751466235703257187906919049508610979887362596317195144358675115052797175184920071878817535101102155063770544681392552765653359482859554372740144911358729314245376818211574502948861776170158914041971580431165653764652042683281190970759285089761668685186709151079919780911611214624155273998613113643992741521125803732788713802972421631545429386019320178443103969871171883403339772837157895935093674405740247584208837183855767019343803859055539105724559306523861279738873704332825658043752076984851746050399138378946561859137601783979387768245564063395570678287178892440993998476675139628)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1034939118256998089918837320954398836066414906859597130492467320072109409243365682430884292974,1034939118256998089918837320954398836066373001222971475661808842746599079960230992993826482618,244591987909753947908883960213991238075,1503458885876434837878261213617526649120151932948461803971042426789277015504816502002522630634,1034939118256998089918837320954398836066373001222971404867790157771704561451257313507831556587,1034939118256998089918837320954398836066373001222971404881082681197721305768956936595617982956,204454532605684985790783463124269273942721041840641504105754054941131474102057089942418637564960379104661501146006581621924407790,568963797281905064874991819243955009055428777675523864052515760665807237482668405294091488276394908166640,1034939118256998089918837320954398836066373001222971404869784243233549520849274576583235054067,9853439018090629118944961558037009452671098622244611231503591162936032621071501151073232052042255865514928628,171958756310635484330620780144294672160265423601016376707538593505605534902421982187015166534433155602387091510413736539053992447]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1574122927128922060091536810477405762020128687263047778996768683399208076802770923025297342007312894428450427509399759094184703415736131685890012321054400404343958660869106572612644774791847649454317479060314547454335940491718510861417710731292499361259655747580154502933830837337753863466665395401966820132068354822228362650251121296158143457522959724311051159225699637009012004112626849977661053995747813565694258604189554222438344309988948121019776414315265803292163360282527021351340533987927030025582882081978494197551844380592836033189084389994676516449084915897094362271467734893044976981578134114814224311958868502814961755961132910276959589287489626794820890691197437117811556733271869783032550921365725171509666220721660363009694779568286195480744429497388416355810146479590512697903380920007598631389885639175737088973659816431690263478206564707749176531638178254514858986185189532336110371751428136893574089284754511456119419618806195900321086922330350050330123831733737651536489530500617430088963244955215980920086482882379352001064786329166005767611735875757805442426581448376596725790651959239520627703913636069906181967289641217178191418529537273880610365638918280061610326441217870084238106398379844100865060054636355834291600373127743811331017324718554682798800435234066818972629830336785077270809758327829987119118181072393468637649873209056699469650047040967258605019225392157771783944673390086987423321809754864474359807025000134659873244669972276402271040383723133804706274846438618636686855557926366378502792169957874963608812106856526531718791438059989898842738433304359547442025501120929766174668589821175539478773097640793346013264699631483855983563657204915858024484597363851596286579256092080472980873301601760704442774035474333686408566515827368984181492570838947434705665801620256592722390932722435963793414011872368182291782711087327582596433600734320348071963033630737012192908541339411479518250070201599734653691442219698574276108909626930519792609286871827097102435357124395674192837503646739081178992546464770662164337914258715751779523908169916163783386962418502175031950000001869821905604943301886655233181335727778673754042077194561268268841178797709827032261242506572483312722136134755138194121918351647852182588360582751517735756083376851092802627839721877837631813140693966451649357507704241339863151163273140599154854516878746463346734120341415655385865811857132125095058680313090026986220178780460848125418763887105393337975792749563424881863850223402953311239206356006273010786405918846044896285467085608313986960649125889906891624699244428513936595121137738405054908373480852541092718179562135318960243565252096760534406422889322962984975841275579706913609241966093010238690531544088278659361505460584374459893325142927233117387341762388289304497791549675944711537613749353073122018872431112049344940188522877459028176020728734)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126335341584106212148295571405566264168258423000851001570775165743616279474012839175367296]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 129 s13 10752 (Replay.Compact.unpack 129 10752 723475608035632447627676720103465830102248205885169625096863659644323346271227314648764343447446923752839464698029987108069810852645975685351482179390264916611980138922398886931589257227183182790761418842569832439641543074645614639991480529479361222825802876157016322346894499622184255188603382705520162504924705797300193813469387198485755304602897278397502164575832697408812537040874790592679270257771578553111825117101538804344751259006878884125418387974323073780834457776283545169926874070263194806615601892231658993670498712382481711984036701991966577799421922194566893917581896503220063893247906039576727082351881727545082046159132000490621886932567474084411110756999183035224347283582300844749635908803780000)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566539144127393548368815258339139215183469923815451069351085540873081192456 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10880
  rw [show get s14 10880 = 32566539144127393548368815258339139215183469923815451069351085540873081192456 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566539144127393548368815258339139215183469923815451069351085540873081192456)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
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
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566539144127393548368815258339139215183469923815451069351085540873081192456 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566539144127393548368815258339139215183469923815451069351085540873081192456 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=233 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b116 : total t p u 116 = true := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b116 b125 b127
