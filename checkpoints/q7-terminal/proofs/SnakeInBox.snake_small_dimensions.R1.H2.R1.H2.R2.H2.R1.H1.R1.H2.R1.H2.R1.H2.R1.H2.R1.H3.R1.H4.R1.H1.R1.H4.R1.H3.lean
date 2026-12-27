import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 21441080778755)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 22541129293831)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 44535120011273) (leaf 57729259741193)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801122309))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4325653) (.fork (leaf 688339998553290462583100424198) (leaf 4276503)))) (.fork (.fork (leaf 4325655) (.fork (leaf 48930482233365) (leaf 84114854322185))) (.fork (leaf 84118612484121) (.fork (leaf 84118612418569) (leaf 35737953378329))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4292897)) (.fork (leaf 4325665) (.fork (leaf 4342049) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4358439) (.fork (leaf 31338833174565) (leaf 31338833174537))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 58827026571307) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 25841409253391) (.fork (leaf 34637770711055) (leaf 61026049777679))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 757673105447744466510940487698) (leaf 4358451)))) (.fork (.fork (leaf 99513654485029) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))))) (.fork (.fork (.fork (leaf 4243765) (leaf 65425170161703)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279119913) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (leaf 70926620696633) (leaf 67624193450011)) (.fork (leaf 35738222026797) (.fork (leaf 35738221977645) (leaf 35738221912093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 70927023349823) (.fork (leaf 70922862583841) (leaf 70922862534689))) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 57729796874311))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933166964745) (leaf 48933703852041)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 53332287299657) (.fork (leaf 66527500640329) (leaf 4227401))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4391243)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 69826438225999) (leaf 4211023)))) (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 53331750412305) (.fork (leaf 53331750363153) (leaf 831958574674898568059919368208)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342097) (leaf 48934106603603)) (.fork (leaf 46734814781461) (.fork (leaf 117105840791621) (leaf 841863304062557165278745624596)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)))) (.fork (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 66526426882121))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526963769417) (leaf 66526426767385)) (.fork (leaf 52232909840411) (.fork (leaf 69825498701903) (leaf 69825364418639))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825364418591) (leaf 4366867)) (.fork (leaf 124801482793059) (.fork (leaf 124801751244899) (leaf 124802288115811)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (.fork (leaf 57731273482279) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 64329148555315))) (.fork (leaf 66528306159701) (.fork (leaf 66528306045013) (leaf 66528305913909))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4325749)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (.fork (leaf 70927023825015) (leaf 70927023825007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023824991) (leaf 70927023824959)) (.fork (leaf 69827243728959) (.fork (leaf 69826975096895) (leaf 4235779)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969))) (.fork (leaf 70926620958785) (.fork (leaf 74225961426947) (leaf 76424984682499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 80823031193603) (leaf 76425118900227)) (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91819355463811) (.fork (leaf 965653078595662189055595044870) (leaf 84122371432583)))) (.fork (.fork (leaf 84122371432581) (leaf 970605443289473469417939566600)) (.fork (leaf 88520954880137) (.fork (leaf 4424073) (leaf 4571529))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4456849) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 4571541) (leaf 100615985504407))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 84122774085657) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 106115288539289) (.fork (leaf 123709622067353) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4538777) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))) (.fork (leaf 4489629) (.fork (leaf 105014166282395) (leaf 122606352326811))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123705863905425))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 1039938548413022026771641434148))) (.fork (leaf 4424101) (.fork (leaf 129204361732267) (leaf 97318390292525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105675311) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133602945163315) (.fork (leaf 101717107974323) (leaf 134702322573461)))) (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 135801968418967))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184537))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 139100906021037)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 1104319288916514748262167855166) (leaf 4555199)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 1124119076801860423673539772486) (leaf 4587975)))) (.fork (.fork (leaf 132506789224649) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 131406606491791))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 123709085556937))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 136904298930391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930329)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 141302345490593))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890961617) (leaf 123709890896033)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129207986053219)))) (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134705544192197)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4473321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506089) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 132507057873069)))) (.fork (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 141304224751861))) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956300021) (leaf 136905775554793)) (.fork (leaf 141303956299961) (.fork (leaf 136905641238713) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4555259)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (leaf 137998977949721) (.fork (leaf 100617461096501) (leaf 138000991215671))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 112159850332176)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12886106176) (leaf 1597587))))) :=
  ⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13690830883))))) :=
  ⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261777895476) (leaf 117659824472116)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 16643981379) (.fork (leaf 16912449603) (leaf 16913031292))))) :=
  ⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 138552156323916)))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 117661971955796))))) :=
  ⟨⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035))) (.fork (leaf 2433163) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3350667) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776651) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 4169867) (.fork (leaf 19932512272) (leaf 21543125008))) (.fork (leaf 22482649104) (.fork (leaf 25301221392) (leaf 27448705040))))) :=
  ⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨(endpointC h 7 0 38 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29461970960)) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 32280543248)))) (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3350675)) (.fork (leaf 3514515) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 21 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 3088419) (leaf 3088547))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285027) (leaf 3514531)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515))) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4169891))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 25301467182)))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 34159837230))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868)))) (.fork (.fork (leaf 22482944052) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 17516986432)))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184))))) :=
  ⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483042368) (leaf 25301614656)) (.fork (leaf 26241138752) (.fork (leaf 26912227392) (leaf 27717533760)))) (.fork (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 32280936512))) (.fork (leaf 33354678336) (.fork (leaf 34159984704) (leaf 2236483))))) :=
  ⟨⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 2 1 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 13 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2793539))))) (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3285059) (.fork (leaf 3350595) (leaf 3580099)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155)))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 20738310220))))) :=
  ⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 22483140684) (.fork (leaf 23020011596) (leaf 25301712972)))) (.fork (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28925591628))) (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180))))) :=
  ⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩,⟨(endpointC h 37 0 38 0 (by decide)),⟨(endpointC h 37 0 42 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31073075276) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020)))) (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 25301729358))))) :=
  ⟨⟨⟨(endpointC h 37 0 38 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 30938873934) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 34160099406))) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))))) :=
  ⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 26 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080553044) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 34160164950))))) :=
  ⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 27717992568))) (.fork (leaf 29328605304) (.fork (leaf 30133911672) (leaf 30939218040))))) :=
  ⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 13 1 (by decide))⟩⟩,⟨(endpointC h 59 0 25 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 17517478012) (leaf 18322784380)))) (.fork (.fork (leaf 19933397116) (leaf 20201832572)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 22483533948) (leaf 22886187132)) (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 41 0 (by decide))⟩,⟨(endpointC h 61 0 42 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))) (.fork (.fork (leaf 33892040828) (leaf 46574649350)) (.fork (leaf 7586487) (.fork (leaf 46708883464) (leaf 64700539577))))) :=
  ⟨⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 59 1 (by decide)),(missingC h 2 (by decide))⟩,⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),⟨(missingC h 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46843117578) (leaf 67250987707)) (.fork (leaf 46977351692) (.fork (leaf 69801435837) (leaf 8815633)))) (.fork (.fork (leaf 9110581) (.fork (leaf 47380054034) (leaf 77184312003))) (.fork (leaf 9716863) (.fork (leaf 10011811) (leaf 10306759))))) :=
  ⟨⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide))⟩,⟨(missingC h 5 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide)),⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10601707) (leaf 48051224604)) (.fork (leaf 10896655) (.fork (leaf 89399616205) (leaf 48185458718)))) (.fork (.fork (leaf 91815830223) (leaf 91950064335)) (.fork (leaf 48319692832) (.fork (leaf 11502937) (leaf 11519323))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide)),(missingC h 13 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 6 (by decide)),(missingC h 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 7 (by decide))⟩,⟨(missingC h 15 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 7 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 94366278353) (leaf 48453926946)) (.fork (leaf 96782492371) (.fork (leaf 96916726483) (leaf 48588161060)))) (.fork (.fork (leaf 99332940501) (.fork (leaf 99467174613) (leaf 12420553))) (.fork (leaf 12436939) (.fork (leaf 12715501) (leaf 12731887))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 7 (by decide)),(missingC h 16 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 8 (by decide)),(missingC h 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 9 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48990863402) (leaf 106715816667)) (.fork (leaf 106850050779) (.fork (leaf 13321783) (leaf 13338169)))) (.fork (.fork (leaf 13616731) (leaf 13633117)) (.fork (leaf 13911679) (.fork (leaf 13928065) (leaf 14206627))))) :=
  ⟨⟨⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 10 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14223013) (leaf 14501575)) (.fork (leaf 14517961) (.fork (leaf 14796523) (leaf 14812909)))) (.fork (.fork (leaf 15091471) (.fork (leaf 15107857) (leaf 50064736314))) (.fork (leaf 126179762923) (.fork (leaf 126313997035) (leaf 50198970428))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide) (by decide)),(missingC h 28 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide)),(missingC h 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15714139) (leaf 128730211053)) (.fork (leaf 128864445165) (.fork (leaf 50333204542) (leaf 16009087)))) (.fork (.fork (leaf 131280659183) (leaf 131414893295)) (.fork (leaf 50467438656) (.fork (leaf 16320421) (leaf 133696873201))))) (.fork (.fork (.fork (leaf 16336807) (leaf 50601672770)) (.fork (leaf 136247321331) (.fork (leaf 136381555443) (leaf 16926703)))) (.fork (.fork (leaf 16943089) (leaf 17221651)) (.fork (leaf 17238037) (.fork (leaf 17516599) (leaf 17532985)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide)),⟨(missingC h 30 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 13 (by decide))⟩,⟨(missingC h 31 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 13 (by decide) (by decide)),(missingC h 32 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 14 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17811547) (leaf 17827933)) (.fork (leaf 18106495) (.fork (leaf 18122881) (leaf 18401443)))) (.fork (.fork (leaf 18417829) (leaf 18696391)) (.fork (leaf 18712777) (.fork (leaf 18991339) (leaf 19007725))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19286287) (leaf 19302673)) (.fork (leaf 19581235) (.fork (leaf 19597621) (leaf 52078248024)))) (.fork (.fork (leaf 19876183) (.fork (leaf 19892569) (leaf 162959909641))) (.fork (leaf 52212482138) (.fork (leaf 165376123659) (leaf 165510357771))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide)),(missingC h 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide))⟩⟩,⟨(missingC h 44 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20482465) (leaf 20498851)) (.fork (leaf 20777413) (.fork (leaf 20793799) (leaf 21072361)))) (.fork (.fork (leaf 21088747) (leaf 21367309)) (.fork (leaf 21383695) (.fork (leaf 21662257) (leaf 21678643))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21957205) (leaf 21973591)) (.fork (leaf 22252153) (.fork (leaf 22268539) (leaf 53286355050)))) (.fork (.fork (leaf 184840069915) (.fork (leaf 184974304027) (leaf 22858435))) (.fork (leaf 22874821) (.fork (leaf 53554823278) (leaf 23169769))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide)),⟨(missingC h 54 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 189806732063) (leaf 189940966175)) (.fork (leaf 23464717) (.fork (leaf 23481103) (leaf 53823291506)))) (.fork (.fork (leaf 194773394211) (leaf 194907628323)) (.fork (leaf 24070999) (.fork (leaf 24087385) (leaf 54091759734))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),(missingC h 58 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24365947) (leaf 24382333)) (.fork (leaf 199740056359) (.fork (leaf 54225993848) (leaf 24677281)))) (.fork (.fork (leaf 202156270377) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide)),⟨(missingC h 59 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 21441080778755)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 44535120011273) (leaf 57729259741193)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4325653) (.fork (leaf 688339998553290462583100424198) (leaf 4276503)))) (.fork (.fork (leaf 4325655) (.fork (leaf 48930482233365) (leaf 84114854322185))) (.fork (leaf 84118612484121) (.fork (leaf 84118612418569) (leaf 35737953378329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)))))) (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4292897)) (.fork (leaf 4325665) (.fork (leaf 4342049) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4358439) (.fork (leaf 31338833174565) (leaf 31338833174537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 58827026571307) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 25841409253391) (.fork (leaf 34637770711055) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 757673105447744466510940487698) (leaf 4358451)))) (.fork (.fork (leaf 99513654485029) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))))) (.fork (.fork (.fork (leaf 4243765) (leaf 65425170161703)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))))) (.fork (.fork (.fork (.fork (leaf 66524279119913) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (leaf 70926620696633) (leaf 67624193450011)) (.fork (leaf 35738222026797) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 70927023349823) (.fork (leaf 70922862583841) (leaf 70922862534689))) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 48933703852041)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 53332287299657) (.fork (leaf 66527500640329) (leaf 4227401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4391243)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 69826438225999) (leaf 4211023)))) (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 53331750412305) (.fork (leaf 53331750363153) (leaf 831958574674898568059919368208)))))) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 48934106603603)) (.fork (leaf 46734814781461) (.fork (leaf 117105840791621) (leaf 841863304062557165278745624596)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198))))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)))) (.fork (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 66526426882121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526963769417) (leaf 66526426767385)) (.fork (leaf 52232909840411) (.fork (leaf 69825498701903) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 4366867)) (.fork (leaf 124801482793059) (.fork (leaf 124801751244899) (leaf 124802288115811)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (.fork (leaf 57731273482279) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 64329148555315))) (.fork (leaf 66528306159701) (.fork (leaf 66528306045013) (leaf 66528305913909)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4325749)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219)))))) (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (.fork (leaf 70927023825015) (leaf 70927023825007))))) (.fork (.fork (.fork (leaf 70927023824991) (leaf 70927023824959)) (.fork (leaf 69827243728959) (.fork (leaf 69826975096895) (leaf 4235779)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969))) (.fork (leaf 70926620958785) (.fork (leaf 74225961426947) (leaf 76424984682499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 80823031193603) (leaf 76425118900227)) (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91819355463811) (.fork (leaf 965653078595662189055595044870) (leaf 84122371432583)))) (.fork (.fork (leaf 84122371432581) (leaf 970605443289473469417939566600)) (.fork (leaf 88520954880137) (.fork (leaf 4424073) (leaf 4571529))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4456849) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 4571541) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 84122774085657) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 106115288539289) (.fork (leaf 123709622067353) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4538777) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))) (.fork (leaf 4489629) (.fork (leaf 105014166282395) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 1039938548413022026771641434148))) (.fork (leaf 4424101) (.fork (leaf 129204361732267) (leaf 97318390292525))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105675311) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686)))))) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133602945163315) (.fork (leaf 101717107974323) (leaf 134702322573461)))) (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 135801968418967))))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 139100906021037)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 1104319288916514748262167855166) (leaf 4555199)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 1124119076801860423673539772486) (leaf 4587975)))) (.fork (.fork (leaf 132506789224649) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 131406606491791)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351))) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 136904298930391))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930329)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 141302345490593))))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 123709890896033)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129207986053219)))) (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134705544192197)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 132507057873069)))) (.fork (.fork (leaf 139104127639725) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 141304224751861))) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956300021) (leaf 136905775554793)) (.fork (leaf 141303956299961) (.fork (leaf 136905641238713) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4555259)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (leaf 137998977949721) (.fork (leaf 100617461096501) (leaf 138000991215671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 112159850332176)))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12886106176) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13690830883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 117659824472116)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 16643981379) (.fork (leaf 16912449603) (leaf 16913031292))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 138552156323916)))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035))) (.fork (leaf 2433163) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3350667) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 4169867) (.fork (leaf 19932512272) (leaf 21543125008))) (.fork (leaf 22482649104) (.fork (leaf 25301221392) (leaf 27448705040)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29461970960)) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 32280543248)))) (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3350675)) (.fork (leaf 3514515) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))))) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 3088419) (leaf 3088547))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3514531)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515))) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4169891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 25301467182)))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 34159837230))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868)))) (.fork (.fork (leaf 22482944052) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 30133354548)))))) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 17516986432)))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 21543518272) (leaf 22080389184))))) (.fork (.fork (.fork (leaf 22483042368) (leaf 25301614656)) (.fork (leaf 26241138752) (.fork (leaf 26912227392) (leaf 27717533760)))) (.fork (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 32280936512))) (.fork (leaf 33354678336) (.fork (leaf 34159984704) (leaf 2236483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2793539))))) (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3285059) (.fork (leaf 3350595) (leaf 3580099)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419)))))) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155)))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 20738310220))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 22483140684) (.fork (leaf 23020011596) (leaf 25301712972)))) (.fork (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28925591628))) (.fork (leaf 29328244812) (.fork (leaf 29462462540) (leaf 30133551180))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31073075276) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020)))) (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 25301729358))))) (.fork (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 30938873934) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 34160099406))) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132)))))) (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 27717992568))) (.fork (leaf 29328605304) (.fork (leaf 30133911672) (leaf 30939218040))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 17517478012) (leaf 18322784380)))) (.fork (.fork (leaf 19933397116) (leaf 20201832572)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 22483533948) (leaf 22886187132)) (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))))) (.fork (.fork (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))) (.fork (.fork (leaf 33892040828) (leaf 46574649350)) (.fork (leaf 7586487) (.fork (leaf 46708883464) (leaf 64700539577))))) (.fork (.fork (.fork (leaf 46843117578) (leaf 67250987707)) (.fork (leaf 46977351692) (.fork (leaf 69801435837) (leaf 8815633)))) (.fork (.fork (leaf 9110581) (.fork (leaf 47380054034) (leaf 77184312003))) (.fork (leaf 9716863) (.fork (leaf 10011811) (leaf 10306759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10601707) (leaf 48051224604)) (.fork (leaf 10896655) (.fork (leaf 89399616205) (leaf 48185458718)))) (.fork (.fork (leaf 91815830223) (leaf 91950064335)) (.fork (leaf 48319692832) (.fork (leaf 11502937) (leaf 11519323))))) (.fork (.fork (.fork (leaf 94366278353) (leaf 48453926946)) (.fork (leaf 96782492371) (.fork (leaf 96916726483) (leaf 48588161060)))) (.fork (.fork (leaf 99332940501) (.fork (leaf 99467174613) (leaf 12420553))) (.fork (leaf 12436939) (.fork (leaf 12715501) (leaf 12731887)))))) (.fork (.fork (.fork (.fork (leaf 48990863402) (leaf 106715816667)) (.fork (leaf 106850050779) (.fork (leaf 13321783) (leaf 13338169)))) (.fork (.fork (leaf 13616731) (leaf 13633117)) (.fork (leaf 13911679) (.fork (leaf 13928065) (leaf 14206627))))) (.fork (.fork (.fork (leaf 14223013) (leaf 14501575)) (.fork (leaf 14517961) (.fork (leaf 14796523) (leaf 14812909)))) (.fork (.fork (leaf 15091471) (.fork (leaf 15107857) (leaf 50064736314))) (.fork (leaf 126179762923) (.fork (leaf 126313997035) (leaf 50198970428)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15714139) (leaf 128730211053)) (.fork (leaf 128864445165) (.fork (leaf 50333204542) (leaf 16009087)))) (.fork (.fork (leaf 131280659183) (leaf 131414893295)) (.fork (leaf 50467438656) (.fork (leaf 16320421) (leaf 133696873201))))) (.fork (.fork (.fork (leaf 16336807) (leaf 50601672770)) (.fork (leaf 136247321331) (.fork (leaf 136381555443) (leaf 16926703)))) (.fork (.fork (leaf 16943089) (leaf 17221651)) (.fork (leaf 17238037) (.fork (leaf 17516599) (leaf 17532985)))))) (.fork (.fork (.fork (.fork (leaf 17811547) (leaf 17827933)) (.fork (leaf 18106495) (.fork (leaf 18122881) (leaf 18401443)))) (.fork (.fork (leaf 18417829) (leaf 18696391)) (.fork (leaf 18712777) (.fork (leaf 18991339) (leaf 19007725))))) (.fork (.fork (.fork (leaf 19286287) (leaf 19302673)) (.fork (leaf 19581235) (.fork (leaf 19597621) (leaf 52078248024)))) (.fork (.fork (leaf 19876183) (.fork (leaf 19892569) (leaf 162959909641))) (.fork (leaf 52212482138) (.fork (leaf 165376123659) (leaf 165510357771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20482465) (leaf 20498851)) (.fork (leaf 20777413) (.fork (leaf 20793799) (leaf 21072361)))) (.fork (.fork (leaf 21088747) (leaf 21367309)) (.fork (leaf 21383695) (.fork (leaf 21662257) (leaf 21678643))))) (.fork (.fork (.fork (leaf 21957205) (leaf 21973591)) (.fork (leaf 22252153) (.fork (leaf 22268539) (leaf 53286355050)))) (.fork (.fork (leaf 184840069915) (.fork (leaf 184974304027) (leaf 22858435))) (.fork (leaf 22874821) (.fork (leaf 53554823278) (leaf 23169769)))))) (.fork (.fork (.fork (.fork (leaf 189806732063) (leaf 189940966175)) (.fork (leaf 23464717) (.fork (leaf 23481103) (leaf 53823291506)))) (.fork (.fork (leaf 194773394211) (leaf 194907628323)) (.fork (leaf 24070999) (.fork (leaf 24087385) (leaf 54091759734))))) (.fork (.fork (.fork (leaf 24365947) (leaf 24382333)) (.fork (leaf 199740056359) (.fork (leaf 54225993848) (leaf 24677281)))) (.fork (.fork (leaf 202156270377) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348552,19959713518988996835090832587165711,149555675439302476629079998582422769687,36348583872420101510567642270797850,337644682622688423273183280481670402075,170161711646017024453073155569078505503,36348583872420101510567642270568480,20771574467875787060727238515757090,19554312888324648241630495588716588,19554312888324648241630495320215599,769630769200,788958253105,798621995058,38944762041267400733681391961641017,180786690887057399296261342489443831867,170160738001215899141187540654882164798,180786690887057399296261375476134842432,4536095224758256227553485590593,32886730854116157514563312765433374896712696565829,36348583891762914624401709066096712,329669314529127012267222960764056244297,334986226631124635566015799560618381386,38944762046103104174287087970193497,43567269502090665129625028923592795,28485177951596327080028,17525824332698954829484502415052895,4753999269073820604872522731616,143572283387420077274761663656783253604,3169205089899514502266808701029,334986226631124635566015735788138664038,140940972135,145237708904,297766625527204496884829708158133866601,337644439194149424428049649083057311852,41216362200273177183272971102195823,337644682622678749505226878858565652593,147387617394,149531234419,129667010676,146314006645,139865002102,136650199160,212692057483959033993285391561339703417,133428187259,129667797117,146311647358,334985983202574757716887362800646361215,304677643984648196863725697,37930847710032401535107,212692057929625910616795628322530791604,6154882267793533346930356730734165266135311712500276596919,2206991148294064896001969964121238533673771585601999573176,162180745131974368052331511499049046245,39674790119581311752153971198857533,49820989348361103308128448824907088035632513493171600861991321,1355806588211595827347554844334657365250462,25962752021863400093065534578921890,1644360053834124851057981014944967000494499,48414526216830782323451978845420447980050998482353579344826789,20528264717921630841987060077302187,35536663516926800410081912524345794,48414526115061308060370550490684160181101704833142200613507531,218039641771102668696453716833782234676962542910066370091320913433544840450552,90988870013115840662748692351494556686562812498431]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 12089450442063683645650776875517140943640941219643431939624324342329113958309179829916444361850037385545381489004278781260999781950571920993976736523532503933531135344725994659461891144357204233615826846704602577248041920568869721667391418636488347816631797388422753724656853629866031746047438305313920842920799201786738782501135432571564806962642643875945753494814225947975049542088519324471872876399700586492025643097867134043381810759596436582041188014180363983101333075080167561461635381107188019642862254442205769852830043932446405346314234457038523655994952413147643483928913625982145815964251758681019638533132110279891594181119845836252697356540256639667868468708488535835769800502283496992943761276906628597975736890991319324641839425249045414516026991317546038768501228830396181852839008985786440320267662798515398343803851459309959817241166788879238494735080905368280943422452136819549099789499454829754668196642541887647434452289166033184265965608855703156327439762914576290808581588603412259504755889541782395312670941718522978905081299887688277240130894903143072914504482181247494586099852748411133704932302689743744828255092655133764032829383825986972838286600007120259655366774794257522275286081732815828722407240923239918758663145316980465503230371867640665249938572876578848839162386580538170514236882026466433197245244279671860546872487527440065377164914588339096964255591305954422846418718231324726232289580615981067886281449368737025671960214295850080528762825088296436516506481383789715140021904361968122150232295316741666901540439859803910946346645021798406284099222432884375669300776785571236806216264894036165397207394916283891237589356136149733925604344421501708000567306947607134623009217452885680078414826322127286257783693889376869185673865909195231796654359403242626696672195590594658594209055343811680603623256936761769704536058923211778552951857234318321269714368101142637217932798551895006658996445286342607131749775768989514848194110528866411354010673158239297472934732545367964209016827857968867145200369538278640393891094916486203819413719316440431726977514463699303852919871427061232255498061431111704038780099939121080809798646836257034995660316099016342279276492832258347150451112416906468284791899535675942393446359513283255146982388699507163955560562694534818072424698236726104332032984431133953241002253047970289155235822248781263594757260004327070723194855854901287157190722278770477206576040516662250902956472479712200815272379273891081997854155546170175794861557351849631358715545051661486530947787831239776721831835415161418640055948059247658887151300799015522542790774677682508590213144426154761341935191090830998086526512900027814264206728864931537007210352748645273939251908564031233845701833876677890592447022781867900204810044386580584803217650295616586676434144512187740608679625301840777568518147411604299103732909446717303320446860977362757028347213813444130068701815636352410593878824320106439466579972681800944067560203553825237057319220734583228703203538194530500179050873667855333590006444588920208449706942009510294878235670984492447049401119936510)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264567,751328401830199965595201289394025873053751355124290224,43242750948432238402841872903017138,271180037251692689122488069898568995555,337644439144637868223602263186231661285,13484440876179547256944574180867338322086082174119792824416535371990625447750951469713000207848166,3723878398533908730527130325740,297767842154862020708585894520412967665,265862395022569459364472591800288678645,32454242362093741088905258800255736,2911758290802637286683556647673,38944454997077333360948870497735420,25962752089563983969351706162402047,271180767438245461506337321580575331073,562242102665333172335419421661247729179885714760532481290475240079947700901282992873270515295337681359620,40242836246231324739646833957540613,148459852550,37321971159045143031472553543996168,4437082994599965164110731023113,36348465030176330186136438178845451,289791500822561956476607493682885169932,149533594381,337644439194159096572332202881644892942,25962752089563983807211123655054096,7405832655303098032860190200639126858159774909499028280082,41657524977320113908159717963498964063937754141462,3961659608259324773984574608153,24015016763624158979734246875468572,212692057483966287548203083734434747166,4575714140242945341170752361247,329669314529129430118844100839923421985,2177964678688214697677821434996383518561058,2269382920401363882159898643131780803465656602816348685941430361825653435721164671602716152611,329669314529127012267078770800868201252,44542568424457712653901311507501862,38944613459447729001544549563110185,1644360053834124851059899494347431228150570,41945152189828673927506035142103851,27099339509208760423651869536490285,24016036850396227171037260188619567,311559842919046692059765990954666155247404367184039165268839021784947855710665206237796190507327604311545044394939184,2733473160643470340087429075761,32453915510860388584745727925982002,3268289863133308068728265839411,218009618434841479800169116966624727861,2236790344780012104779603512117230752888833108517693705931252114635983334924951284303781794617,305741993383089884747231710163694392123,305741587804222453912633502745214980925,3941850149484205748954369037118,4476666848432088471460024292159,35537218114064400044272287634625344,904031575804392245143645056591249485087655456158094147,148460835652,41216362196644038415060470910030661,110356576607101797108096338200095887757124739273544,24015571422417713554258430401975115,1481004570367263352856031381048371540398925,562241828825091686796237615197667000256467459674340335038757062155919198766529425576887364538001315173201,180786690877146625427060612515202601810,4605885061461677930625709573533489055788500073999942503304648187676428976359164213250810505949752328745751382,2220494056969336216092106257663500560007347687793033632162519592688542611939436000224349360984,32453915510862602248077773164024666,25962752096817538833002882751959901,298534343526,347394380648,3008611461075817,3171359046341483,3175757629723500,26015802104631300973,3576019054072688,3580417637454705,455856722802,456393659251,475723371380,484851290997,4134648807789430,4139047391171447,524584588152,4297396392989561,35240300048910029690,4385368060695419,564317885311,583647597440,584184533889,603514246018,612642165635,631971877764,632508814213,651301589894,651838526344,700161627019,700698563468,719492518797,720029455246,759225815954,798422176662,42837340469862738669863241236419485,43486615319706200879726026239841184,2232716272827343132609716931793956828973656498155029249666336435384668899738016020461449745316,2249012560638019021299864497301231854262068245304356739671425558979503950136122714110916924325,45110475893359959425771834543510441,45434994447018386152554990564086698,6542160761197483,6383830549861292,6225499801588653,52284005576271795118,50950777357775344559,50986810552840819632,142263740549316615541681,49617549139278894002,49653582334344369075,138791064500,138792375221,138790015926,138790802359,138791850936,138792113081,41944676733798531495709248820712378,41944914447302065171209562179834811,139865527229,42269195287456958222492404841288638,145236661183,145238627264,145239282625,145239806914,2204197769158660327399308381102680702312009614219038725921073867446313234128737897004847436739,2204197769158660327401958692156225534718935940643706142157430469093707561541329306574882182084,146311386053,146312369094,146312434631,1257425263785782639191200713,43744138338774029258,45041333361668068299,45077366556733543372,140937761741,140938351566,140939400143,42593713841115384949275560861864912,142011306961,142012093394,142013141971,42918232394773811676058716882441172,42918707850803954107855503203832789,143087145942,143086883799,143085048792,143084983257,143085573082,143086752731,43242988661935772078342186262139868,144158790621,144159577054,144160363487,147384472544,147385390049,147385914338,147384341475,147387093988,148457952229,148461097958,148459656167,148459918312,2253086632590687993469751077624505778177244855667021195936341238230818385323057977953248973801,44867086978116139380684467528078314,149531956203,149531694060,149534315501,149531300846,149533397999,2269382920401363882162548954185325635872582929241016102177786963473047763133756081172750898160,150607008753,150606615538,150605435891,150605173748,150605566965,2285679208212039770850046208639055828754068349965676175946519485420488486119271365252183331830,2285679208212039770852696519692600661160994676390343592182876087067882813531862774822218077175,8790089617590857224270281020186639074617155929896696187968504653961176282868847608,202199645275066062476281,27313001374957048826,27349034570022523899,36573532514838189052,37258163221082215421,299610343562045745599486,42269848960903835281478738002482175]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 666392026125976057465891111472796320376583353161954902953749070649042569562160334417267148993888404013003918734189541594411030206448939110323024527310840961920005596774680775422465615290844378151161962496057028905079982428144701341808326426879643063094375556011187014087445275165497692818811777627171435015030796308424254610224734737641460299418820395962480165878271038617304490784386064518463648605540196256034141209421322283845560370913708318078860309290631888148000274942254451062072558837476164441690363861848594046831936896664622400575956278638551474030101125719706156945367663789694166127515933181335192197685160089141085263982648844274019517445139128897176449820264769425392854825460117632989012978978199703276067835775985157238642273796032542173372880718633902034165326166950330883848443000770627812225762084214775390444326401276606641769714092375932710325057886071689121851672840515278475725531827833488131103770612816696255511492223237105206786911068803088918561591992214501154645446632479524512390601271553646616224735452822098042030676642522480200208411670044625015940238347191290828787655349702285119433295018474759225338516041416907660572657611389718542817670066075945536074409383167909631866597775798451175565518924238764824918036568090611238589609733361841601227622107650188814707024668102267601237797263334235795786139348955766053661838645390616747463242098335551438246769564724291555694223202952614129184200228917092816632381761093806387758737691571571300201223490347314738426030551691846824418061686532011041562990083015260732514759482829175035665775643686355839247136397194874280618401947935070363616234079007971194761355061072686328668449980898631762187194349567912871904100815857825228142867480251753169050602123514568747206576521361376459539478961479789409722974560573308280290897319064716654985119715422867047196674425142934380144027146324883791369444142453886275546691023471153461086051752789752211852278092235311324284925094289276682897311526992270745728610043936614983266107937010494291822580354269284441524367725820411559289232812067255963237498235671587926116894962666402027644706071067079825256964318163765271174833828177168019197264740581479634058035958576544445595033937963581137398468985162761939555126108049408509068814166389307850453087568443054430822199128612108177082775443204311162849835042323307007724499713354772507212200103177418721212114120108307823240448352847301236670567533752692275788210103631696246329780767812354364690248210531748704185345034857630796631359905868311714440279323821216685787700347288120409667524390869348594914363694178875372866695873226558755741095725096855336293134044456807867097416805172623780063403137454467804144639787117217198980401829109022892468883063905376602441640793235150328565829575158763050300976990606285842318156893066464501680527749721264819507206065471246681473406813235625025556744732464147867258966974935203111451133732325377953203977288036990198526379162971045546413407741109417815848699872148258844525819086185583412876341387621710507041725632142051140097234198197230998789450011102667089334373362852419311734211752240604269452287738100366098748579777844647455723951391407414734264562073239779469417750820941375880190017930610648834653919423538146888480581105229033482242813982223884289795386260677791202138882145788981229785874605603986287530664453195822367561926665069852998838880812738447062419818853753143625379319507757757233829416289968825209667626709406395693607631543436971650180738369781763718274231206848846038776836459060482959443895135220863593552053056995664750891832142146690536382288157872110445180764162484167420752960339641600506136437212061427103233291254758609443270585046298113970817198430784401268063847588844962289554729497074891167840436091465174079737750272503382540304)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [127616597381139409817474135336864093184,167493437809288859307717168816780907521,167492788613715547790515867301322298370,43163225779453746131677400647472131,45191149885203199064922868645237764,131609150117448007902241212715644425221,44461220852975272587126889360790534,164842121859836052098172418626199360519,146230658288971620890431637675098117128,44217990394058842542234905365320714,24646544938501084171,1656419483987263620482208780,25979773156997534734,26015806352063009807,1745890915183304206669845520,29294747940331787281,29330781135397262354,33871042882779812883,33907076077845287956,34591785949463450645,35204271100739326998,35924935002585764888,2364936493194184996876588057,2454407924390225583064224794,25963197756440607443559670334100507,1646049911643011139763741965437907510020273702895482522511784103026199395477411068080199668764,37159692081219635016118158491751453,37322020676646271670718814619046943,32291636424574613711617968346076192,3169281252668908119266956416033,3169281252668872081673844429858,2852329912262680086762054226979,2852329916837526664636671988772,4437086614293784211702045217829,4437010451524426632295009489958,4417277155666058993048671425576,3723878398533908730527935632425,3723878398533872701730916668458,3723878398533908756920510714925,2674044787859293618926168249390,4753999269073784576075503768625,3307908780684068547398021354546,3307908778618033211142551573555,3307908780684086572792720856116,4991683760158784831759117456437,4991683760158820860556136420406,3723878398533908756920509666359,2931567749578026538715247285304,2931509719957967308410813944889,3248480404358026903089242707002,3248480404358026903088705836091,2753243933792595895187973280828,3327718239459457803828832244797,3882421773157893877671758271550,4991683760158820886948710454336,4991683760158820886944415487041,4991683760158820886948711502914,4753999269073820613670764811332,4753999269073820613670763238469,4575714142308998702820921644102,4753999269073820613668615754823,4892646137688395506226247963720,4734189810298395324043813131337,4833217761362263787724288037962,3684259480983130226464554357835,4437086614293820249297305211981,4437086614293820249295157204046,3169281252668908119269104424015,3307908780684086572791647114320,3307908780684086572792722691153,2931567749578026538715785073747,2931567748397308810611199841365,3248480404358026903089244673110,3248461060364195340917863093335,3248480403177309174984658392152,3248480404357900795702069695577,4496476307207441694694159094874,3307929330356966659838521578588,2931530272877618485211369182301,4753981135186490356633856152670,40891843652658051479112226904380511,40891873368057206489992163032306784,40891873368057206489992155247580257,25962752096817538851015082238055522,68633035745250450048368849511433811696080638335340593359278617200873103566417847412658409688885466211,562241828791708731765833688175474738255432137939446106358969096126461460417287650518229730403300310881380,30506011848043777960030395153749094,4549711394572603867728902718383357571207631976,35374939035030261663501614721930351,354244615838900883189965544579389297777,3307948677597569300769808782451,38944771949623418457329287430149236,24015403025096113002293316307948663,285803330275256584802972368094839116922,36347989610424589072672802137445502,7239232804119049745371730425634590856876680098575943128531986326590599,30506011840787713996911619969029256,305740289611161948329642283204863235210,305740289611161949215212099532488086668,3479275619725248328983523385117586881175983248,38944762012251852933385782236812433,38944762046103104066194100110496915,212690516020761455292052988652118086805,337644439134734347909319220987038667926,36348613544293942248382821322200216,38944762012252443301271329315493017,26611719851690145441419647567271066,18290419860119582576849081159317836470171594548640506663156476848166695878681590469216020384027805,3961659608259324773984574411936,36348613544293942338457013966607522,372204367015233805325378681560091399334,38944762046106646003185838929745063,265862475865002155865607695309296112808,1644360044828210083534873206837636994733225,26611551471292768548348385963545770,337644682622694467902191211262225814700,305742967057593103798700479629672977583,37159860451945310204367207345001649,2249012560638019021300196037250309661967267020905218531964278338540390513140597953862807164083,372204042546194121397460360335843202229,32453905642403350847595833979311286,4991680133381362016668612302009,1845679437323790776218712250996174978373877503358501362045469750007336452782982046286604244155,180786690887019922300633359198328100029,41216362206313673940457628393936063,1644360053834124851057981014944960557257920,40891873368057206490011954241606851,269408099156990343750078204944663368059641247310124228,3666789717468756055520180534594975302442822852179804280407148453795016,353595011675925481313622101479824364745,4753999269073820613668611593418,341258444614200906683808091031364788934652587824747725,196739779833653141571135832632496231631,36348613616830967308897256181634258,36348613616830967416983647238526164,3724022261739514582722989003989,30506011840789780518643240049317079,2901980534962489597410538748409165874566360,337644682622678750243096641806947718361,337644682622688421649509459045432300763,212690516020836418285482280756957943004,36348613544294532688325962169226462,329669314529129426429441249515931178208,5392486335268247272759700901990848625470136483550482669009357865751779,1742442458414731581779862038066639269795049,108163253709872121097190618865302575331717933470954,2765985240045063563448456260643141984326891,180786690877146625427060645501893612780,180786690877146625427060665297129739501,37321971167507623768638601145193711,40242836246231619401088478442165489,2931567750906282192812317611250,265862475864986437616253205729169937652,24015403015424558925480083706877174,3248480403915305045320213468408,329669314529122175530854708355058373882,38944762012251852897356984680977659,40891873363220765053538114991789309,23366871025125746707152700604683519,341258444614200919313745958197302217302307576102360321,7405832655303098032860191580090586048660726147649689097474,329669314529127008725411999445253887235,40891873363220617479517355325953285,311559843010786637793060967480544505964289609076561659395897404285187470014915034719704136192619817106060807388632326,329669071219445975590504187168913102088,40891804034950016725963358953182473,329669314647975300667699457731209991434,329669071219445975590522201567422584075,329669071219445975590828439737497818381,3114393154319847559569623827010099400595163079416817489168,1595459959802725429652189596414422045134519129371415826,3248480404358008888690196354324,88431287059663199562113333663126607758584455468309,4437086614293658086717048526106,265862476172014912385984982352971142428,19148842992262549350840910433326366,1030085803425866628615685379361,11683460271360928952060639893886244,2236790344780012104779603512117230752888833111075500004444509820152641154994596350135168505128,83129692697694762787252224767420543835581409244928674750463629155880211974174445873046782545304454768461195875626,2204197769158660327399308381102680702312009616776845024434331572962971054198382962836234147116,19148843016445345784024781799429423,86177518896,265862476172049973448723401007897777457,354245183993966258135752028319805183283,218001829662727834747198721987784578356,40891873363220765035455546491966773,26449272401930184010181749831210294,20528264743312024857154649294214456,2253086632590687993469751077624505778177244858224827494449598943747476205392703043784635684154,289791500574969112473386983034631886140,289791500535351403996074101564446774590,79197345087,180791640716103037802978328794078909761,30173936534542226073260384209791630775028882414756737986746787622193311205255492506948,615378959296248039395661127,2765985240045132897769147393483157471630664,25962128096455789640779783964759370,285803329829580036330057194135986017612,25962752096817538851017280993006926,212686865177196978851373818865549481295,36348613544293647100473241506714960,25962752096817538850997489246410066,30506011840789780536655439535543635,24015403000916416018380011912566100,3169205089899388377286107469142,3723877189608053087101741962586,24016086405474498940258565040117084,372203474579310141894088338353777874270,2700651024622628291533423876722973665039711,24015403015424706445376282910922080,562241828791708734749773106639622345370721532471736412432297647020698613388073309494604114037512947733858,25962752021862366931282223063635308,212690516020836410021160769758677701997,1377018814961397298710094143134070100016189727008232814,265862475865004573717246933364547753327,3723878398533908730527935534449,27098388727737259745465289083917683,24015095995414188626730668753360245,4152127990820226573958276153550868164364326363594021326639509989856631,25962742186043669632272908510729592,24015016763624011405781651561878906,353584951561122601090581810463697343868,25963197680277837977869680838186366,289792230989307687936742755783931467135,305741506674584039602324779197553579394,350936555684355638941192705867319154053,329669314647975301553575556216891381126,8190643994598696187601974161605256366910374977995456976265,27098557110553226165562959485932938,4991680133381109777697224824205,36348613611995264102518327780742542,24015403004542750683297541253535120,337644682622688419878622027969315345809,180789044280397931634582743388680099219,24502874167286566609022247913330069,329669314529122172874523561740882941334,44709034578433207803510258334613509674680170078479420057481427348413603152423059308113533689431339252196258142853807565018522,37321971167507476194809173950993820,2504641069548526305335372002714241869419934,3049095516376232303599166139747339716335008,4437082995780556760633517315490,2232716272827343132609717026166936209499819681372479561154121310123863622377327961045983139236,11280538133259982205459231384879482356524236259778277807525,212690516010925636152086164764332397990,24016086481648780129022466124453287,3307908780684068547398826661289,351586159847331051444157930458828608939,4642603440866570056375354393641124638381686875386733221603246667838657706561360120688156034906177288007685549,305742966938749651101484358611524523440,354245183993957793293813470082250151346,359053624936848659371365813,455767690506018993347859897,2703702151933648721566110946746,40242836246227044608562604036068795,24015403004542750683273349849847228,35374384433056663080494796507846077,26531432361618984065268290575424725019679933420385203998228930827468289119508945278400,162184233775764140360870569237741704642,25962752021862366931282220647486916,30506011840789780320504644432991685,40891873368057206688150538851947976,2931567749135250637747737105865,271180037271510610378578591138880165323,22123733193708408635636705927702473109338985934,2814859607994071457883925199271443317233103,22068687851210498055109441380160976,40891873363218994166107038874834385,36348465030176330186136438178616787,2931588303825807262225699214805,40242836246231619959596413208761815,23853846944154740722340333189535193,291118375831047045676109500998177461722,246647580843333732037694939,271179956122054274515806374113321948637,289791906470754029510015972627910890974,36348613544294975410161736666748384,2901971893276794588750624522022908462208481,26286993318060046896767398479762914,981873342138933371907235151074264588857644951395210723,68633035741175382295633995138607756134696305900811292280147594741999689992344683901151090137121265124,2901971892952276043554826052449351789286885,4991683760158820825363171808742,38944762012252443193167331306804714,30506011848043778176238367545791979,2901971893439053865579837921443282954589676,160190229681277142994366686692798502381,112497825749077833014131803464053098886557636612058702289573359,329669314529122176121204561909292471792,329669314529118546244116246288116749809,40891873363218994328232227413595634,154871612707935082248968801497979327990,38944762031595994230822947792098807,30506011840789780536695022758958584,24014927624687332720740317417149946,24015571418791378817263514471896571,9099738621699757874886991609405729146024957439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3251374099841091231461640733244132368799147602159170619721227915600788721735913863614571906783166507500892195952949319318687680230101814026089338858486865004551994988963587683084591286785855046187264414383298986164235327107544951252513194427129373909782364022405339905194684646780209726266482174865170462337312401174243322129913517841421446358202173192809567771470628851030194028792776138018445535683214884014699580051168944225323159665574299985088932772880938912788326191502407393067159576483799272727522068755481202335566618196785449774912206650897684623867897961508674109558299538588313139122576036668233906330094503697897216035642740078567590753511575782788373213362581905466315139901733595234154728270906927823661475840124353795535612778505550832470837938185968777980939962157364102421171176087836621641896891960476237600648392432806598249689985623915889168297890998285149764781642904041707186511426448016226986987573771286720199293359679492822705752961289461232079959596784160402038564512494362795495566106593977451850535831606379283853065109480794340015542354581636193006794257287929704134699214339146000139545469963714379011532781345707907868906470880465385549843604594489189860803268059670704917995164996310458415954874429678528016385761464573140153167118850985528984082223560528837980485977541744613500210033683184514464937716422835512661492320582066531888612326805359774009029457600231549035710029668807659964443412722659436153378256701704140263975635016509531618738925604655136509122157062378615633596816886274472486710252906472702951026603605614348850827644407176324450478529206162883885802224831625361253622131723206804250771530440885077339350521630661468419895106442228371415567154102540143229825957782384659757488814576423955960922206708370551613157701880076254252415129678900489445204886694279671211258274809207665620882713931629470933183174077644343845862114554184116421197334477798879221950130986025909314896704666984209733216253227601909710396565559415848689554518944948340506583571415718381189078937392005011784221334306036646891726139321816946462742726640257143724846573057982445366218302920353151898324982248078047170126180849452343449704618598693186389035106215335073147863403501149957492585447117944705008963526680866854285970596158401893816504767720536891365401789107364770962613405970262605737118944528047946775224029864963749897114071292870141372714223316653089287003120095351460667294971557458779758794245431717325074412301629252522415168625189372653546870539302855069226048697009637290146244315635904176512084063535807332166135124794542674343971597167182650295966024082067897019539958019754743926160385304623089609712478431343912102001968100871808665064639537207972371859238459342072337728240360594953708716776338394039056439671141870685233685013133824804144731928224100101683711121652706205361242657430108269958770456838482499424349224059235991798201867329456120055476643301479042219361968439421004322048034682043542018098116123908225142186494556606355133430704566688603135359897554723721361461446735231529989387124645282260735938409616322836209844176793244153321015874961668285328415649265002173806436240860355073503278806997838850109361304340075555498490642148280831522130832172035502727950094909431993029431327230936387374801042162170950978766369162799502518987619293048054989110845517204308739599170775915375218716961515503949611240801441237148184179017503166785429678108903286290482203507815276569035209574878610142753410082138880703822736360647310621696901365554593173911201132732986148902875670078684174222351581084312009731695105580147880310140128367679552456052765130924062118164818640444958377166879513748272746665309104640838806594811686135857711505776812263344683822311184374736533403697879695614541292107344430883837324909542291929755097779737839399317376118924796492770178158838978846491209169668784938276663528039904936781671140133228744379543049797062208973464271686802511427968341137192802833924668033369366536666849658907475578966587823496991883180994368528130211020283778319434112772963563037519545433946198980859943867112844490660768490605071678074882114512784419220937040064369729396933105128130495790948483011449710021304496825959682)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3724019843887875353464639591936,40891873368057206489992154441356802,116933333969600480352173641170382078465030152787470,1860302161371440558946515012082776323778007607690464505253809264441182870216742490,40242836246230291289558373325346399,3169272790188170816862733473377,289792230989302851790598324310127548002,27748455833809861944499745350948452,18724284073673029802803578541171153578082234402436496156120868252777828485337604425024349728249445,24015403025097441311990608369849958,329669314529127012267511116365095769704,4991680133381109799686920509034,30506011848043777960023795668063851,119857585710319015125355296985217002404918193133164,271180767418438420582623331999615293037,562241828791708730770944389163208580179169965327473337535173647367165317569367101965609506523930387650175,3248500955949368384789242484442,271180036964489387983389212711083316955,10750184346450465534142020590861207845908911843,329669314529127012267204875995997279974,30506011840787713996911622384949019,957917871879097844684758795216991301447990069074073374,24015571384941455868053897580418940,1022711928802361818762655000318903422287346474298051639190961087764753397451472049368194979744,40242766921589419978316412020594625,181244044981035924937849545678570439377933604231135,8378088720287216253267393335209146871520033241574497765491383057046775545095032400410347734931424,68633302796592875546788737280527392261299047934643782858646328046655960280328765592549858385166702585,99636264927718288728368486341008562364245301402252818764830719]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5279128222677815244538342024274345306628226971450600302953167886825511322300168561874884951385409566650501473002939369330753331255655183172838215341860170070235671263972998760157966436928051790084005091874863696821234550900641367237934500989448122010447156697284461068478654224732332487425547195363004218497183982350321549059316144411837452431064107922709883171759764716727996995842899103007534859140221861773649100407339878450223799128165382288042178240370247294974057037646808254570517841747921952718558045275348064963088764499816330153204200939269058109449514842465863080813770299123966111248456632335427016446363086349129965275148983929856339812654236517850282502026873297626974634180592865930955194624533834910861046392115146058602053087525699639304324547506822631125116834084422721426399112499911649215474942655164097691000669636386997706006026374689202212004768705394349390248100967418185904625806969498876783112119011430371069263246381069644162115741229287808570408515359648240914716047877249764444795287474969085285371147282269741865624034839167999887572104209981186031974473812658323734356595422561332332274692233751528161452449177744841978029943184886445855894944909124220182021161345472177294381858298021137976324590841013724276875264334107058482558914290406353419038331095881136068325567175559531275216415189926965620409077741396013021577076695102676034136350857171149767668821465322190718681098312962850258629218042093047905680668428187249492890536827833289642337343797693168335393272138193946330163009986743240401995387703436143733680062128858340148709554491195090794404844679987780684440016717241220755083889758395053210711582491341289360135113038634344353654947481605782148408773496097371583039183500823377858281005529967584825852497129521398505784047805968812758554452878336325765377706363691522177506915723641973774950409728539344833427367730672215550040820640752081505018945738963083941849359025175692287434276443562676572871565108882213289220781967929532381698672412118249093367729629595458088082010486639322775000848889702825148864877042219003673718514840425666329778983015856694432851808101176879613447133404244762988250674414899715673117417269839184256844514791964814811776270115317990106822474823219011492189701313841984296875693048313565710060116626724648711418573550310942207097951768914574618300125371999510087790014902701940522398643298049021106727858565110106757298618118933122825299688313612432119385340038877390228053322249432372456603205613664665539959430311833108018777897190520808334183063220516960461137027175099293205033061731659866769192605647490433851982904423359778683877699207670257539432320885502507504735778468830937964909008999546823613390666207674176448841463096892104538834307081658426437434094713860030219010076031259917506111026748932346466363440013957733120454162550827610003596237794463997120682)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [265862475835275876673440246468148992216,271180036974392908297564157524103141698,33103021987555305858152680596969830,8378056120748948019303669762612456835377942317449639028252353230969057907166514165207993027762687]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8240866937693467999838813234628928485479800715601111409392751804433783903587221479783016550990959153228734537526895317632003228262384871840620171165070840710294557585938328870038478803689812746768432335862086592827473550535513769251640440223955561464245723398836931207176180156591911837105955164311514081429672733078796839177242108979759931945335782633835124606990243348866651450332664888834667492744987095573549539953551532193666378202476654104959378630406901795571339817864484189746035474620754843442822031431175993403262973556689635712037436621825786664728195306536047645543538340514822068404214266502115668880850667700386555209186856612924324211981544276294931936428524080518192117419520788244058716366968165299829474713193229760475266322762944305461927828178283569486972961571066420940069279667435319198294798279942058154332342762035860705663764090847124107048137548045705288795470789525065642476513591678779304258603323991252367351243960568369500298961009910518938095987994745729073274145818062063210869215880749226700683588962886473099499339833442238127391998732420882575113370443230314687684483376483395384259669755176499781377559686849026764328540903864674326108564850811155307583622114737332373055875924564854196482134936833051499962682176460514765605580565617265266238228422454248852275866898046134335441935913286104814617073503699791893963132421283716764321293742613428591900105503471571772837259830051577546293928350627872856788219100886450093030847677671759541835555757326356225258710262866490242930399783277854440772840378774940054275937650278414556952729374731941403217658170712701120915323569381064678432937437786365396050188790838743196138931681417809560213728549126482237338432959357030386591260595413678689601749706374185026725835815126706314803846279922229464372481020384888696751424023885401673721212854622698817720693222915380000647925603782270570163442262414961876349753798359268359340447135311375683433259186354318044942034004535775195717630385817593589812848013845068147088467372164557196631703300680549714381812652607468528168493764349405964398737246565421770136603497415646060275577174726768539824323174191990791473945680041098650251905386426566048382866644314250177617777547247677560123601222337511417646562809342596645927087587989295255384285642671942474169322212785608504805045499471592628793088862969921373172961563016508098183878863747737450431593560578233962547070586886009634208568175850795313458446778791541582043460486970809361175829448320725581573501465827206479843822184214566161770054802555041513526115284919872492362571111140913220869524613808765146583699915985963158605946684797317725136478863683659071378165937318712944683090025594685959004657458242155955629087244820597742000541901773869979558876535503893192576)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [124842764746382057954425659218616140415935848913336381737177867158783373712337896650938882,212690516010925636151978058582066207237,354244615838900884223001227105633671686,18724292226791017437335573808401937324225346915796707952726049324790141031907359616460003030964743,4753995645838190659735691205133,25962762000337853134059480454011407,35537218121317955232211248051067409,35537218121318102842218997255215634,30506011848043777960030401059363349,38944762046103104066176495039060507,30506011848043777960023795399170591,36348465030176330186129841108851236,36348544277686380020871756803512886,1236420307810151956849050499295594937749334796805538983667753206220728835035318629820391594334575875168826,136649415227,44218158821613624406017164292528781,36348613616830967290882857672153791,33573947996895769596106735701895120209944526396349812934462535968909906613530028776133,271182714648602611815201425556213865158,8440637148672555252794107003268385940210590076772611015513814874286263739952134830303127216663278238537194194,8440641630896269888368474648297829850893076036715486388697461895954554703831496898653364633076083336430066390,367551906770712188408509281501363378915,18457285694182916042504200827899951334827989878578883005376939333740928538360349055006187085470436,4536115777825355249546074102514,3683341862126736581206333209295309750955064783747032049357820184768222886910597875,37159692092101738334143883918809844,1426203646406363384273394834166,21905774902143333542426947486849783,23853123972658047252902510973786872,36835133924361464071286379633548025,36672854840491326993900825301064442,25963197755239945819331059543710459,3169281252668745956693143198460,40242806535670677038394628600503037,25963197755239945819309065552829182,4437082994599965161911707769599,36672854840491326993900826643241728,5159836853209985630387390552833,25962752096817538851015081432750850,3723877189607836879129082043139,5268813058533514346204580944644,5427395123654208079483262868229,5516497788721093635854842370822,36348613544293942230364024766208775,5159816296010221388152397011720,24015403015424558907461287150885641,22068687852418981315028874801879818,4991680133381109799695511460619,32453905642403350847580440816524044,24015571384941455814010702051973902,24015403025097441167866622859057935,24015571384942783979584009139952400,26611719832346299201820073306659601,20445896999212123640973902074780434,15577564092362419610404890259659539,20122329328593268078390187820587796,16065570082696290027129054286584597,17850422154415481065726518270892822,265862475855098635551324661907005348631,41657524977319446616675792362226858838780171885336,1377018814961397311337922372282001047773227418799971097,1377018815095212671564847581162046185396555404418620186,14274088619335996136739946431877354068587584283,1236409098150187445405757798639782377865013934380923073646879980779607084233746096243163369453808246692637,41657524977319448158416254658033963592196535982878,32886730854124797821054468377034102546341315058463,10293784030392232652842124658276762142943247037845264632417578829637000164410999726396850462324924485050932001,904032306555553959089378686600246694100966922827078434,13731926382360396385415947527518626607452636124319827106595,447606166683197760683615782468577704922341420401486074406953392933,593311275814,3238700239455442390779820626861948184307864425673944899255440190210977974504758055,43829788191502278695720,55635704398676391729961,36573528116254743338,330041766593454182076881707,3169280052007283877461758483244,16588297037752119720421222809604102857075083730190295371550212245106972997904945035256478379907885,14274088619337862673033919497624092194050939694,107872386159347065404812297706829627713147262336835170689194799,4753999269073820613670762748721,8440637148672555252794107731813672925887535867386661902030432493998161036380753126351937907068707223363492658,37159692092102476203906832300874570,108524213413721982187621044777635611778373124201298,38944762041267400859782167568882516,25962762000337853007934499752778617,3169280043742926342063968492410,2221506863867792269269239825649769678379958,2373971973440353332822661843203198518172661,44645795065254622735960084291545078954147832797068917206735085987341365198261675342559234742411283367497622985727]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 12184015285856018318392919242223900337625085164027906075892792351491017898970167254527095948825072262288879644031482391693972624793933074657615047991860122518507888147907876248874317617568840578619158193531311137827423227458767046595620410471406516721002714284185027665140528566170759168063325933488596964577340810748762245662410820358853826697526001458591326152989221551818995777520827246620341294632059402975407000606883127837505106229124419175346718546838954684138645880696225418568525561808841857821378509441427039630331645193019214153536616479534039900467223115869702374593845661736935173017749635514339231671940725524905187736833645593170604036342795872489234918806557668187115731719865696629834043327991738107049798592228206091269337217570858224640006530570537879946929825775196718072790473933391827417513142319928812052352664955849889049672915556105366112643570638156154192213218504938618269932434903913093594231979023012438850635264764757561955072262875213790089804242302740777416470069983243879576568410092616505323405693140646702107615181641916042343488409116966114686694883554241257966751818403547143836325113836462905539752154839433106371850878365426216674509734193537063164190755931270128298753075133220428388678287864134318359270675702265823425741099384257998515083708531619346513393853408108646432746654619778658820026372269634291020025311073005725139398277516274749618078658796632185026671717042729470663837592643369846098532937705996460727364938308588132831728884935194858027465867973120873108946201853397177557935384090047517588634394030164875415350715137103064135877087176970474899542672691077030387308400892433285696337296242305902369996817956148521397951458601331558936334837318509918146803500683043829254469280571156099799554282571165487631942104378867900991850288723818637478778492621708139744899780895116336603897775602355415457649540241152230789818939057911004561995531249318762963098522991893810582719742178413319548683981807942907044660136350736912852277656012196235143212591170098276272361392235067710944522504076546815347350671228799605375649213556281807829486856357129945954701093615732886294263934273102847410683014205874999873405015713581115124041288085744776546774667842916544141537945310966431722240927324135671228365259251244993902400651477140936092383101163339500330438213624305247675052291836147211037031986191644913962078828667714944659524423426452472874285283929015288146810614065043081762172997347233135575862752024539971331833504391658534877098909018196319235276908234039821197377479430462485457489592581503371166316364758182725730650674544676024294574490509118446282751871976505703083610806620273084436264085507435826369462743866408351173176224887066223223042545293824266521970146664728285349879451351654589993802587548007803321072559413265400121923685065721002754375870712379950114190635518425439708912993541998566187960302619315117878779246971840713981394974288536803053077052038003837980476892535268389779579657150015238200516475575571300660820480710686874418208081742046372090648703900026116079783009245401979148132709789807265594442939548196183119895422323151702417755626910967587649057062702042904822096320398433787273285479739272982646128204913095762378252470494257699667275418293)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [9913345703617749118430687352421218697973042455234142149495122247922502506191268069681262183422980,981873342138933371906910622617085846730924689570503688,24989711405600417246976269611572238,388070205934956382462778385,27098557094836009810795287969995796,30506011840789337598651277476895768,8444846463303650031301964787026736475956473593695665099118229878897366502670453981814172030180379,337644439134734347909319231982154947615,297767842154864438412470994213272984608,36348465030176330114072247071153185,18056788124947745402055134258101018201964835725614963646324653092029082501414796305123171488603170,25962752021863399894898354881600555,24015571384942783979584009139690540,30506011840787713942842038577437741,124842764746382058506565366961861243410716317895498417933266584932414298125339834554883118,30506011848043777960028198278011952,3179184781248341409571515669554,25962752089563983933311912147688506,289786876145961771415217476801295686715,8378056120748948086016199076503652325165470780288673659910125817157504737780424171013816931425340,10385623761770341198625959405952067,1022711928802361799764410837763416000238508622550632290918533071114128548360806764129776933963,20561984040458467506681897055743414843471928401,329669071219445976476470443409854176338,8378056120748948086012579027588975160152185911301920494535460401277039543060009753300288227351635,8807608129236054349846955999616948319955719073314758601290778394582545267066639293796520535845965973877267540,1022711928802361823288433891578087702573905173394847965643526606289017958050863401582689623125,1022711928802361823288433891578087702573905173394847965643526606289017958050863401582689623126,1022711928802361834145267392875064811780872491084896515774458281615477550968603106975514991703,1022711928802361834141291852153252038368971801698670007094775466582061521759829809690977606744,1030865046789996341711665219000690998982641196638416430126690946880906066196964917814323420249,1022711928802361834144604825225772917657278754522117921331022975154149193859307504650030259290,1022711928802361834144163113459578321574882930146932191702066104179930289119777103099707104347,1022711928802361823285783486151567306363879051071466048125208198402402965275467095884714581084,124842764820490806636689129876884496696214840413069931290270843427099226536760562459712605,1030865046790070450458470207465022233988739222035376812753177338216744036906785133891258784862,1022711928802361823285783486151567306363879051071466048125208198402402965275467095884714581087,1022711928802361823287771323928795808450311436832069371200091299827689600941567799257204890720,1030351214437531112239569104463874006591626015457549809703692750525007134872277618324206295698667032648801,8440637148672555252794107731813684687126121090613477332576741021804484058616061276323932581011423832272116834,8378056120748948130485789760383719856371332507283675299840865394601144558728595299905155125845091,8378056124727655483034009272823129350566333941355146272302762004450911203301192216561889237376100,1022711928802361799764410837763415196573327063824660746067618481057587711756111265093858204773,1022711928802361799764410864726655283441835088292232858265370786923840964835640187752919702630,8440637148672555252794107731813690114880304089810137812466663304050164680646592478225371930585674203200068711,1137859509208584523495324853889189420388933979564204343385194761510336476555390354362588620631145265077352,895966529906862859603876097310852651846755759809614041548763310104857121616188882725463334462996300799081,125775294731143934599504895161419303315631278489751762763098406652134979707951071641215094735411190890,8440637148672555252794107306854869940502069826177845694821902476023668637991072204391407300200361814560709739,1030351214437531112239569104458445479413035978253925727088753929817534429816870833801562543245583039175788,1030351761584017320357479778402622808662262314544086483599283538199869746890373283294365497683872112024685,1137860329494364060141230271596714091597498128096719650537078483980161475094006838084403899983628947528814,1137859509208584522002505212187238358851496306246563667386022541708442111017772529455503870457083313888367,1236407730717889099610914339626600859645231783490601726433713776111393749700708877591955991475434377288816,7339757812997020545886889354039545313584189984394606007675961936636325150202789021184700289977102578600746097,135618089907402352421593809017928588278025897400386511037464665030014818859245466428224366617517202546,135618089907402352057343391725604427950166274559388610779728117883608482935826725048390025674940849267,1110983392521440071037696483496583116468112776741531995361664461979537551661036242916539440992256979475572,566724053073781058146579581952386728959171020093894961879596601586059748953038366225467654166156327099509,895966529906862859605333173100530433719729407170147101538768406137009237875962400102267109299859289644150,68633035777843025669690979592209577920903058760229619635416367038599277333755702400063217427101621367,40888035165988350508936989838082970561906942663307564340834296897072545132659214898619655968757671677412660845688,566472684159241969198722552649271448252212617243688389131201463265849823761805257173190230487674248239175731968580729,8440637149766347497321933870541839515800914788794591340993256500704822262935410964474973260321520383093218426,8440637148672521877996671467593657215794631023222230878450103383222034776480246257626689399388955403524086907,8440637148672555252794107731806273993414932854106368789536184995701874779597460280225407295634917391975160956,1110983392521440068053757065037863263535819287860606954758927557195451247018252381557582458917056726277245,1110983392521440071038000040348666721925871527774520535297311947490906025840405058881509806643978245872766,135618089907402351753786539644649321668422819517143005384402245347767550323757456136924226566444129407,566472684159241970019008324037773448331975796841114199642221334367128132820530079627167049553870864465181390917442688,8807608129236054349846955999572454301285723077030251808478521088671338953477147743146451262985113544742247553,135891329333265364749505370913817351907294356938103110361052977043468633992410602450823520603351391362,38483127561230406174446409679178644559843689987939667665141449511773219630908442030619784890024004202092090727555,7339757812997020545874953171392057111685620228011924206000309556184514916774846411253090378907547822303845508,138898865870186053667326888099155524418583583693817780100414626693314142677631803424087068666662853765,1075146109281087196450475153509040164988816475883619067353966932559097993308485292028649430936313483336838,131243421575701002678603409162023657705678448758934346890605301248931772417006553034646113887537175687,1075147476713385540752802246041559362949917367801544368309026637833048161326759412485524442175530070023304,329668746621658110020739245842059762825,38944732330706458010655569989901450,1075146656427606004106896828326797686164012729130338598069910743617120610489249589625860948869897364020363,82977532836717522870934674288275264264033061395797329715910468258481241093646546651385327988852620305341672955020,4437010450491282843585693621389,30506011848043778176238358954810511,30506011848043777960030401059265695,32291804823107943934244923040177312,212690516010925636151815924593944468641,24015403004543193477223899436588196,343610791872621557239770770623390915749,877108569188086326858592598543887985618277684290802119848149228712,116933333969616434252208668891460359412122296523945,23728934877907250036687133182407866278515842219,218001829662719371528591656635179572405,23853123972658047252902511779093686,348271771580987055188166378730661354686,7847263242607742227210763747446380634049648053007063194821,107068917050387563242925899095298320969759679980099353473817824,2341268975356205881830385299460412090522906,343610791872621556206735088097146543388,2814859607345034342104000622520375800077601,1110983392521440068053757065016151473767762121190854790482404284710936580544928596631443773500326548708643,30506011848043777960028193713593649,38944762046103104012139896580644149,329669071140206931710863664183571389756,25962742186043669650285107191520579,297766625527204496146905902017716165956,271180036954583449817358817478283369802,354247699230681711719838945666519899467,1878272012945142553595142228770790831138349565895370979765072267479051131811920692412447563180,40891873363221060705883835736956333,2221506860865688624290464253700352691150257,1110983392521440068053757065038767889232985820637353603079307931475554918773452698464140721292118547602867,42269215107799165185415462130982324,329668746621656897552262067939249233345,1878272012945142553595142228770790831481640540766913939171657917515947527534760276462510644683,4991683760158784831759117426125,1032592326545229147376317276674649703183365073921922021292386944858385432472879475296120108840797450902993,25962742118342052648240021454495187,1878272012945142553595142228770790831138349565895370930755769582879905462683197814938733223397,116933333969617100732574493059120497116948065426918,138898865870188540283508937031261994954391160441388926776189202339878493924824584832173646354122382824,126048701071744795150975633559311576711051725647173229994228974277394895947641337961155850445732814334,92604047179142941369756217997916184503285472347373235198860799]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 28582352495651402426794643832166521864051327916179417293657484217531042072652622093232297627609070692535127482668175170635213533485777242941072893787528433878676743794040219976562102172018644178841407195931008805762031419964096062444938609636610820001381761641641413140219930433787708315612309514908049397590529902628438172115825473230642712271228004686295201564778250647379890771783776497384701463276944610219387530740433320498371809317148347945264993620765374629653142183617742919855558309227047703727369716212971013933068868148566714341490232992323890078132261526501339479973630940303768761841448041432915584740898865461385112598065743643749708456661478368149477140724597501100370557107028746973979090757339174542663722817351168330840597281564733144130691807534544618036421616048074797732540531167548744499829816872364732148686716069459768403163669235027029581030890497224994985964881156453889258998896730630090440621739878312447411833941258883633498641752075786386710677118870196829406703297927726179679977217750709558404355688508641262681606780460374323010441007613100816638435547186227860910073594489995933745038368541169090858393516235259664003531414801208914068475496605586382022133807851786187863573857515084354789252780513680242727083599979269941932904496952025584015033970210695579904575486438664439116677187522421066321222111310440771924807029324833642810196690003354156692041763236102200891857468657686927902576265078030102743954973470512267255243018061058840901997796437695745504580507089369883534400486427775104031546015871038529434910618990536752086172326999495782404939628209710084141741194808505615574946707608634489217196203189261301264998954501623747936930237867681839084335523038304805521519517963695661688435816509635174543172762938122773088154976794998403641143255793821718897256836025369098819728819263764933033567001482942976865067261758459167671429693527722954336258491827585876120847067500738585563337583313979611530121289898445301908640672362027750076277356071563825188585768554520710290884512611378572614694923981491705918245293927341984057585079082805906022539300157082005255538593682693274496730721424445831476895915822053983165196860767420203172199021752357180359577083881900259581872277070391818455250929388956150755971388632189764709367465558904884740614203831276383693799805538949701516763160636675695316091874649409204008263233686613015588160917872900245326561434800856111401363171256584143050727123147379020711287287254202830599786177874887702493233950785462969877530086891750347497716672994361298820973211955980002031584642866591232094280340597436012954297358068810192493301409968176938171643634299217745989723150872154705298134388737394377555664327255852909921959207474607489736458703301564114315140644987146926701910213918159936938608853119696111483812203042279274863744220080245318997758833103109598506674930428690979466016636555035328724043199212410673459880281119097598348435027967881911259331165343059235758486730377862498997932679771255790859848733589725651894406131101795894024300398206333442337324276631977864957272445421762180911903701905783936959740442030970943342157670216659646619450728596207211480747265209415381167073786742408883500594386708849357474712296927974923841300865952547295496074818457017026702332293856983186636246196005419035541967650423261930933420360660930790884)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11062487347334487942603347811156493484757687844,566724052806737864362431353326812605319616623442306212300647876719665153206353575627158792721765786295845,68633035741175383145655402389638655669086729611023649697764081662874129403583449002648793727759392294,562241829092090066286108556705998079230916633336480159487945342387555946510736605458941218015712016178727,562241829092090066286837102004744994761930474202797222414092860607874610437182626264305566161305751100968,562241829092090066286837102010172748944929670863277112336375106288496640968384527703655140411676679052841,8378056120748948086017102156074807824036213392047668616596783562682253986956055863087056585596458,562241829092090066286412143189998370710666038571159467575547079792453985448110693739024755099288039693867,562241829092090066286837101992983756176707247387366676105565054284852375129032654269631623444696842477100,69180182227383501056329341138440726305385816147697545288551756525486147499248419161850778932838768174,68845086071330522211351209706999804191365230747593279444745579817573296532854634110153073703585902580454607920687,562242922884334594112975830159573669555628655316805638929571760946078929786870777304984876257856572202544,562241829058715268850572881977273663271863082956343095776454278158592474622163929021123943692877003071025,562241829092090066286837094594051283573693967094254181858066757998595591836186527739020189654865454145074,68845086071331342497122598208999883954544828173403790464616681095882355257677088086972139900202128586113556782643,566724052806725640653753586149908761716876576211853343134967010678519825872804955696357630820809909050932,556591068934515671462648746319674768244115096267358130511136853814565477606845679820489503937105160362370126594547256,21156323114612010691695683999314210324800398054198282171173133540927985876650515400276162269781690262405598746966062042029625,8807608128688907863638838028190129860637027150795704659024846928471809851204307498446829613184101139580296762,4605885063922668829551890174984693045149221128366293783765577869987728396775138563410403539447457731609468475,4446972005443589870698123632194,40891873363220765215667701577129543,329669314529127012709926804134576004680,14986306762304256800331431161711972008295614698507636486156001206082776381635511078427247090179659,16815703876996580739945405455302284090326228557,68633035741175383145655402388203011549114290891317836477365199309872277825938740977457545378378391120,9321351819217830368447779880149791690744384101161662601967184183147692328886092815198583468447605656058437203,82522998075646438570965223618285390041339572907794353104892642516243732203779649178164383218810061293507982761557,87990549363443588043315068865755395761305804791446375331438172,8403941170816714108608334597488860342330347716114552301080143404117094329316197522563877866785412439500496477,169927248696630171403524615694577761578859869796074238941804766720780035957778293657870156314114789117155753982323829364767170142,40288013329350044786271,13069553010992042246355860416995210182237063697913593568867,93547390322090060801171575133398600513230898863717,8807608129236054349846955999572483253062892487739330596399121857592609489283278116888462265324552270274207334,8378056120748948137897387213845590507064457404511331405270990171215392536350959877983556597816936,573443560773404666014008731451227703673108224716322268097092334358941664713714471884768511150344328289897,9321351819217830401047318148265171649073578747917117788763039326197269768662517961494436441019843881809845867,8807608128688907863638838028190136193127335258073790906162045684888202984145811644219901705903326959910362732,3733735970368301969457898135150,11084312856437897085170590507099262894285920541019777670783,190364379786527528689797573576860951731489330011776,1075147476646595198198100367470131333911357214906691469611378350629044529583765748073186389040575362997890,38944762031595994212790944479878810,1353055303008051119527581020855715185626376378377838308,36672854840491326993900829864468257,131243421543101464410436142587582082238447136064426434619971817508292322693901237807027454776029847336,1075147476713385540752802246040654737252750835024797719988646263552944489571559095578966179800468248698667,30506011848043777960028189687062368,291120890849841525408581173294466277217,297767842709465203822978041957615837029,904032306555553959090758058844574930838964656335495014,135618089907402352057343391726708801725466099792617453052245246524708018101379465789219713413384609639,131516994798434204699144950049758887890129081876463837461429797996589821062327895192345938468022624105,139172372335174746434448707844670562668865174884590080988919995119024656559525710923628234587603312490,4697647407376458164517690706206695399378607485476574612863882161249399870857404420323420901431258482160541551,573443287033259053283604460797424027302313335000371141517429537698141140115109314125853539341092272578417,1022711928802361822381157788985034529470111158767966437619135128595656377089805765093267447667,42269215117471162128203851665416052,850780496270947030184693009000118460968403774504092543313112047479,297767842154855974751142071091638738808,68845086071331342497122598209910524819163061051870302450526286695423188682040815689551124017837992982684092178298,2941604261325332625176505393085,271180037251692689122488069902327095248,4753999269073784573876480516055,10055260174329265215640566799751850676236224102863897373464881362854416331026028176119560608198835494820356057,38944762041267400769710189517479898,147921208319571930333813525538793444688609307701272737409030203402709348111988118583051908394004881379,69453588567981377546764731749924020205222924772141443514958267249518161626770002347397705062173220849,2232717268081003732525522561999412525380695885952522558703565951722354304400747170652548603890,108163253709872121097180694791625973284947055878132,285803573664171828623017455461854552053,22068687843956943137421666868928503,886037200932087448028730992529014896608996151038943231]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 614833666363360677298876571737390269742588703112941586660638048950884256430997920990389661649385014415903002698185740380708190732192066207775815646766047983134315063662062635394115474125027366622047883110566877668389586547754588598500537337359821987801925479950256364099418808199866409734222266247269677554207695693414820180142489038454560341356091959928802052912879117677047190221290384114526809859778832590441810659539759957947307283258395206749649929853130047660516059112584227732525707345022218947265041698772153419096363469941751103630209282020934963382197856361097913777125211442442122582061278531423464916056375089835016919506566953602229521606703347307307924387317657257767429632968427266068983064531137147417255185229139427792995114560044233983036755400791281685376516588336430468439511007213987361415988728840723969702591422198644947196760767391051919793457061784808485145479840031187548961226263420719725587647670874997545910578178282670006885253005046604190480565485719598310755309945242131466315548921472866979215070725857506279978785316465115509361568717260647922631286355026680428011218313690405842513763064694073898641372957996769732425273020868194224673108831558229526340305595159794958018170670480400839118145912153179885979419372378443853887834973999071760778488117336750906055021276220225389128183774167278834062016308628922999550438200888936687237141926298639746726598410450133856618357651831443440656909503524901519863341320750774340369968160886188675925966549427729268441065262169103487206341158660122009902220918015124612566138712501736739612905002271483653664534928684804396224004780359980628983995592673648786476290298990941497556220543702811803610617521088292449806780457906313902618024065675528181596568193472179793317480307958526296633516798971080219624279177409633668305695840251466968389883450539141454788249171861320782460442792773797866126649531873004949160848971989382161830212831173805343549815397267402488336331171482439964756522810204547579769675344883932840744658721356707952828600796384030560613717519095560976217161774056235120114749247001210214979472131186171736814512074175234774431055107981928890169959085981236714234436195195378967884512996609089660295129845499739478418438858869108698776980244335886230768085544795888627053727187360197864130281737453790127535075425382479131927890615352259749661530248686143104137156540013242050497695845249928031632682983239357907952924755377954374530435086065606899767450871347481080607761690350678736958732558854936392484528692016888951021198163123953119790409474571310510553595514235501711630287866984734000464858536685040208393806080358434850717214783083953380465087683382085107415746365660233963226112309266495267912797892239434160250066796624423607514108233463790273383602299949060202648597292904440849113892696165675905222190370891938697725594699938109483195257749789203210528934158237626381522698371579499644953352655624382088200473850358289579507716758405182854375251868980234453901499891299995383004763629659866952960525597786045986217083351918945144941591749011590831059290067760985938967937471255252568266892292356814688880240456130838848983585822429248024574908802563994675516043589)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [555406625929409567760572181243700776640521,61332557071159041949484380256655588334472363782821816062958067152644042795160608944937750258158812395671033847820,1210124213193202091881370448720941423039310391442991349688266982057276794862190861097887703053,47371563053654512607246,131609150285827197681588331264302129171,16054300282751328023577874121267283873173714530832638645705168574345133437307239440016415593177114,6694332663857071233732945315622353086419219979769395388451,27748782766037111967896719491538982,30506011848043778176200983613022251,1742442458415276322546730273846432054681645,1022711928802361822382483059112971137580069379888916496652984238166044337274009821869898833967,573443560773404666014008731451227703659628251382746948199758826815431849376895899673498224909792523165744,87987705036732405075616722197387228625768682339287801393225785,6154885262410789754812506545413178521960051613177848864828,135618089907402352057343391725604414470192940984068713446220574373793146117254513778103785123135725629,19554471368832030211571950102782016,568963797548903444862489576234475899621814346561871233948134065343011930643308552462794601823355181047874,562241828791708738729876893281735611461487470018054720575525182357105115443531935201148991354462361722948,562241829058715268850572881977273663325812595774729427211794771545946827545465822052529939275736896610376,502436307526934871650176043062522579635997604108876317187752314474960517769254840982611754257277368906183133741817929,69180182227383501056329341138440780254898634534028980629045143879839070801141450567846361792732307535,37930847780401145716818,47375869011728071925843,4605885064742620844816891709561573313489277040904286897722269006701451714311602406180317896887472343425851478,3327628563989701228865123143348620497539175773897156852437743614729055258068230234,68633035741175382295633995138607756134696305900811295203552282817379077616261992262624799956094001243,8403945653040428744182701938939236374186725162355961895286537863125161627537992242801065145112760997906587740,212690516010925636151815924596360618077,886073373097388156661730417064471518078129392715047006,12177252340817508617384373940791677836912238690,1137860329494364058648410629894761925753685021621722345182301284767175086705316321492929751324587578204264,3723878398533908756916214210666,3307929332865723853856846684268,92083167579989791896280010764055662999913495797877,167497332031996843532411393868174729335,2416733410593332912086616514682,16588297037752119720398604847878094715245549889945918295987308848416906170366652186314085360574587,135618089907402352057343391725604387480626789870976716042013382707738658624530639602179813141540610172,16554922240316159057234976814412893999355219197119441734770333320265474989835951424482545781284989,895966529906862859603876097310852651846755761014940186359992871774140977234787255129707164537704169971841,131243488333444019112381431065402849757417872977601505251790947407541844259741228553503774115299958914,36348465030176330096057848561672323,131243488333444019112381430160777152590885096230953184871416667303870089059424321995241399053478633604,16020925481335627979789568186960703397243556030744498969635168923245328462772499681668619495907461,1075147476646595198198100345238052850752065986052555097541434247213452613931373263604723540874297994223750,34888131550802225155689387042218119,25962752089563983933305315077922954,2896598495838287357994034758253653700911243,886037200932087470627067274175925021106451420717097100,1377628529330326676726786424707116045312141,10794834846150292915297037800674564365531324558,1256565433397489337505142170199800066277251835674470780324411388996966829456535100977624994159527247061135,13203522181380874157370691610346478247218815121,4549891071638355204385110300131858758770991251,10741033857842234868568733911252326580730938537767035379861,3564770762747724797092596520646413332822672702492388727590552746777261347570819223,247184888090969915992337787073685269678335532732666030574817729654686231148217767378919576,1617136797513395282441248437478981676146841,573443287033279424640564053629176712082680044975436909713025188220890379851078020793695512766142186889370,249065283611406573668704413,11196324490950294882225766679309226676273094872,30506001937269170889530877608206557,568963797548903444862489524348764412938160403481110170211387257201022331610133372946524344708065579344254,93547390251300693115780874041167889479332961853824,25962742186043669632255315518955906,910066066968730706679114304947423165629213724210617452757539234179,980554908393378670689491460491,1393964741398404388898849013837313238049166,319035490404372014490852825457639432591,38944732321035051327637748905189776,271844407573464186166708255270979117458,329669071140206931710287196826682007955,40323936174083364916466161992638868,11285505693007184423805394908505548809824838039,271180767438244252285369801768826577305,4446975634582358083198315798939,108158837879176643950506191402753393608966096920998,2285680203465700370768502621723456127719605844192692909292789573424533566860687737369122677160,9927175894492873787544923174035928164954093292352289102411229875675590591774208137636376939124702173819150762,4753995642296361760984998617516,36348583872420101492553243761090989,30506011848043777960050192268566958,271180037271510610378452472757127750063,20446451664062114130562110789820849,41982057438879422447973705210446884175295637813905706245687886953651400791203932569281452654475208538822764837119427552059837,562241829092090066286108415882008083367605228577148089008499136468866227541702926471418355374275950649791,14986306760811740715476132748944629165193858063513774856840474639521032378715793520559432998691265,68845086071331342497122598208999809835846477705815493769130901921913209050472370891773969172891964923880868520387,247184888090969915992149067446613039309034046980022844492709323289592566237601597715751364,44542310872472918786137769783337413,26611719828719521742976185782542790,8444846463303650031279345831624497344247473765827269581603676331303010636656612730529603037274568,674797087523678950576353592471112852034342405488783007963653536747734815989522122653981743881394057266373332939416009,3228127601690414278238966501282411693277225600490484998231485541520339389476490560068560289878952133269508611302441984472,253152766927887355697865358260450447848452319028050385682815738312159821600855954731147738,24015393153007870083274670648599004,7339757812997020545874953171392057111685620228010718879855498326622845632919227812880686135077473114434675166,14317541249997768330766022927895159866923262437,1392048759772008913380389770058944032059618230459469806821255174746772086295958929102356225675993351632345219200266722926480989463014,101481502951098344068212286592590225197820770880473733990528747809026015969823558833790612126696704419589467369962884361509282335833027246521556066738675,47375057994317358604788,14318020388172696730525442357800960131483148793,11196291815866810011968004041531986138970038778,337644439194155469795017474182196634107,40891873368057206742228918483984892,1110982025422987483798775892149127991078442738373611359019781909156618290088349068257726256720841965412861,212686865177129277677183714539995570687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3505058464460400524250988903203610501780994979525700518391406274110365247493056687873212806364904819568727449839239514312032668784315158008037447448901343346919898896744225327413575633079796550869535632695700088066279906753331010324961911978184762673362367421519553732686871840622106077586507754763572293373423511491521473243837372532714907877714707088302070468540898745858527716636343489403435137202990481405102692390747592522276970537368567867243231237176052808055466032918893525465957711567725046379925770769045695324235089713835324964076072288902516227129886289022753792679042613258422165166288389622864397483249978636680836259680330845136188905483987464375676450397820933983600346580031126764445638593567046459755032551352682549726428871622853907811270916655367381081622330787654762920631552347836101819105624462091384895454848721988882687142544250808374448564223970388218887646266715513962271082155148530106168836606027489175616630334073960852600587068529025589808442731247685740428899569516020257991930969409724749019320933030738659623890648070522247396272418212912785480608288194428768929365165371214456854225199884147192041752752824543467147968657494939215900377931678651166262691637394294624692007213881356015161300990244867234451362828566938373402530859686933150057665645227925151583946556401873504049979489649841161727470534344740573326543243391444200542948015908170425295698819164102045207788427083397662161883294019412267679342789868954958826775199976847759853173463677886120324928532012128389839118440154793177908942500990541300267258925795628723521839698043925384107931968882316202724448782014959069113191477262385680863265215457752638702900626876717590689891050432151111629427989265477990605456626512162302516131425351346284140117013143834962174042398240332332824363461895966803407799792478108482423115250368049827924434084089472438648491067791437200805193314785575481104683982238116994858394284582719210172568612486184454153591987017649883198294719641752848275671936876112959167653347242130915527464164908861857321370588254087608478050017125761760776412315386166005197603357820458390452017074444647129839554699190314931845210352466996572311531483874254948872955754935448695509682019609604312614485035701070139351960761358187514662669820731296513709321397609458748645652270250529161860612074438431344986289597334823369815265628238769129190114579984833252801606375509269196284187616857031196926773757684355185009049300471211873025222014400946864243890231610431632804739636545524753026347938745032499364960211912112226100809073264167036370769717496378452338230090935007454547701578782873530535417585509513479541032847466943474544500012785874995157395900761877208514051621368441926634501880188834260227904615781905492327492001281613867722780292290119231424847681240951693849345882653478813277516416327826102504892053149832173804679868589912053474648039831169614866890564797581745761336028584926735059020107865098051349505704808371125650589510489320567429079688389694821895679064753298392178852361140332585852650844796213172225819753105008704516928583150314666405486186294768713607274735725246452754761537363407093112140711079722821652020036465630480870498000685128150183973600579157808961543487884793147694864534940060715480402672712296453323582193077373597614542103759570268150408227907453061481556211455630656670030386308)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [212686783750385253642010752775200612864,277024282275557114521795526633950883294206508949683304999282222557270259287789637011087874,25962742157029449853411226125115907,3723877189607836898926196859399,4753999269073784576075235336712,24015403004543045903271312713064969,27098388731364037204315770187915786,8444846463303650031267584593039274119038809612303437487366336434868428065792484615989093623505419,24015571418791378817272311907099155,30506001937267399984085400833794582,3248480404210452950499029426715,7405826668990339655455143555888901741899178205972399235613,271180767448148981820602349378037621278,1383003664255448561511985237838963123902946215083483681,2341300876746955265890076960502016124559907,152538011224159364992726946825773608,25962742157029449979516414812234283,30506001937267399713873821238075952,271180767438244252285243683387074159153,568963797548903444864614459279959011271604765007291926644517573693641303319720686096923831629590667829811,3307929331389984325761059299896,167501631902774783491905689480229069375,14274088619337862504664399796668290998189957754,8411471665867385811230162378880374864435902687993934462892956672407759161818666486866963320644354,116933601937926906882782451130246118097861403419399,112543654968936352920353586962009383450412436824841,289786876145964189709578563828674339594,32453915510861569230414072198472588,26611551472500956498200073198609294,2285679208212039770850046208639055828754068352523482474459777190937146306188916431083570045840,4991675297235109457012913382295,1026790974837327369534931931015670760162126752214552586405751209685816144233685533277850543000,40891873363218994148024470375015321,10544766659305177203909880124860000036937766334167423394714,1026790974837327369535152921728120877918975840474412990964806827214227160941664630449048232873,8478225339785949216874778432705670464899567340592190465177544101613597201662337908337180477072299,8478225339785949216874777328291425625589302408880308690354320546604083456440428028852858569991116,8411471665867385811250969874437273293653547588599481957348746259340587409128120594218630269477854,19428927197843978945045453286013544673725459842519551950917001784065167659103787525095,38182532481023097728447539244217944004833394971066178010348705577126423067358090915149868800516134407309373842427,101481502951098344022723867590844136611577307775422302751950561150410126322446606838041677261181475616827368070284094331783937587385770832312687552209919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 37835661224819054033005426109079006362257436144493720473590442265347401456628317004866753978622732405195917642893960135394994628090027769475190958610313215322921962888552680896960378065661556855779574230038691463912510414711959829425218254815190153922761524873786650630264893441636503765390316827046711437834573375847639846867894104076926343467819509215682902324055098027664839132348890272433962283322985412118452584750263344791721575411932962155234614869829507318595469438056632094095407482181610748883126776854453405046957186488756590205605058609411406194256250984095850596822578367989954221366752295420433412557107470560223589078760472078012479190571615205536689406801877625658957994372675305245732677859254499527714392099010355942165707285151574468682329021879527873674346725501716658219814771731942095657139595843218818715427440448422919171897870887257753724747749592087677642924474776242788549426085966591903619995511722926039438925868836482727746283288350745652926827384889620171174806436620350966740672189692274558719296388114982516710526884068882365425098581794426563314064904811049109463348605911627208992098054174501592873154958070664318058359187302411926870873385365069381432331966343981263640108024830298024486015137600268691087988702813381856548997109986495190282726998597694704118225296898658200843850284534593070036492629327798242695779547495735823888660178523135424013821821251892845743847972535963876310964679427382777811269524295445836703278642823952422904577553824690043026464487917229273322386198774319745343140690938638081943309041463750311558245804707759886556890032797437190316976350763298700259803197383786650803873953823706964048857433095925448476277235175165106434577837490726793344609587158095472923546632540291162145180428485822905905292533913379041594652288383712416646145485731430199660465924172046534034808687301595694486843500629653144146175532581754994434686047773655824603598605526437294953436153570194433279667737732161962988513761244172583898766340557345956546260738547087492983496988818385960636261617099363000243688061046799317079651936640864585399768025925131429299855190794932892510549102711953547996357111580505032583582772035456226395195223796937074599219018469639818051499580833494712120407171471047837840783474594365851234817742305616044271621360098699649822002432165887397848749982967211070961047803861937403996638132011564254137939156529134501409120882373077790356825014899662957131163557086789430288152361675578333729572421908816058338397763030344385756906401153297765489477441120711055602064481785841473435990705651810659942811172653243785727471685231413127214020946717443896142821366761754493755774077561116938661168203853814281604286759045377005918040451636417222050416712042917768759805493907040130644834721222113363330848189290067821897260143471288288231211523627549345053260527156799200200256641761447392709490094959186277023603166002680705189828548551368322188629443671053101201062683475590648997092232)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1034939616673089504013034341832449417186194141709022056922035063955015171850722434724816594320,271180767418438420582623332003373393297,7171536714892235045580014709345341901808195542800452347035116464350611,271182714648602610782129703237834253716,131243488333447998548205179236350212306248914868251301843446552492497150023469627303249934942115833237,26611551472499923282298785941792151,83125069008967150818101725243947558142584652166806695595996056341875707865197952894471556208372229071122362115496,1238660052485539418504905959245976366413318588733549257171626598827769560034116832381990451259717435106735,81927092111403957496273181944898218127671672610652867273336748934712906464985459408743576009751585152125802489265,2177973983284185192088931905767614252426675,680998443423545388712693906840926543613583545077372556308071132200470633945628556167385459434657066501246736696190388,1959776329474584627577806013587265709979885735253433195083498909239066564189277795351940670907,329668746621658106478640128922217883069,3248500954916242623680628401599,1377623211525729327059155471279942472181187,334986226611317596708823565793022977476,93547390322093383871161032586934931778786979358150,108524213413733280138807388494685556780353775052232,44645740016805614692171482731692286128476576195602582897268927812241519741443331542193576538435557007364408321494,135618023157807479528903316881176096671689359649552389800821513528742901672888083133086596905570510297,335779416007320160625891030803226802461905821939698149127039309008164432999119279177418691045568597089200752360547724492015773183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14103496385243824785178161872973941034349255697432514742669101296984522185672824196828364797698277618509207154661433314515245613760675938431916853573263168644004807733707945931491152205765983707376098197273284536530662320516792293245536169463636948510849397337230944300686593700284841743465213036061582347006218441603388644519952619436261766473212982592310120784040811935384147840345594303729944252685375109319785482773471808370054568572500644980568128609129154937792588964699298115245990584931502928778971533710671403731242137771343697177850247461367630719188824741250486571046492629796154656160999560041906204000847692032780903167728008177094128187762299501286068316665617168506029248920574574664712062326476186600015153774081941526276019592541160092801518267430479904695313931767699136027485442868223379738745272351601782610930904845543199513995639686131199852896609034030446155969964634289585113600791154180282167580973590358861083164325550079944020881330127848538996493241889228828696613467195344394720403616752481878139256855028745186226033213590712879785387493296150985664697971867036676738748640635211960198318254632876589665261256716722573358049480148442050221121942213361484150373237922685439499770396726037814207971288020506631766054286370204050553116312801098526750863195938212512707568507105800697339432769494528722748725552062987266603915121966041355882298423458792670392040777603901593772260319209696642366895229089442437633391782293592644163500700964062982701484958300354371978739707732304288029206586314454951957975336187981518072723147092815110109530799583082689683744282314130585041929703459103312994757124307340121210419531773242582667743521928604941347016387673722203826314010306769012145433285316348768009962110260845860505320122246776984242154739057891798982718007467276022503277910157801492871953326793395544244748370415051706814452586640811115177885229146873249830864063913305855967814345598844725238706550348580400984623833504296927188605325508006267170628505598014690375994710090422125782593728200812466062554846117754182745464983345906032151122404600962751665347107898207870610299657963800241811533151408024658346627658253576844107150009928247481598702329365095410309873574120407076369455116846488102173346629663164758234330409759894797208803800161425080068372578166264381619781703673496368243086069936695760846226267735696155029701745908918442008338523388900452421938641586207461428689302606345107064441336825859658363608378711756074619275320799245690032700999337736125738260912886102441775279183892300472220706262695026956135649609962914820402252462561193363486660816026237980113829212938853761617818090628189869612387648729580448396742521226035119400238491900687108652783103193809276309322767381948930918557603115699241729490063218123642808992789481367849143528)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [131243521708241455376601467582991311490136886898211346694116197726395211281607537317749993162261243578,16588297037752119720398604847810691555961620603788176172789432564690640741316366494168806802433803,690826548426544785282578831239239885352096284855817253633258335923912672861516029358231892074771165397147121669482301,1256565433397489337505142170199800066277251835674470780324411478199947623579027667120498084752973270984510,40891843652660117802714042629531455,4660951429520617020313514183420612096841242388072764864649825132426969729848982531103488533413931021278226240,4660951429520617020313514183420612096841242388072764864634850951892389597962655481444793982884851348003727169,568963797548903444862489524343336437602690721200288679766824356985714078350676159981754803521741465429827,4660951429520617020313514183420612096841242388072764864649825132426969724531827119430873187162602728845322052,4660951429520617020313514183420612096841242388072765085353130087843892134476315879289420070471350358634506053,3046560694211244281532529453087083339302832669219920805573584924374158579970293470305741746627843146003620273811125020486,148870291225347502543857994131015782085246317836811275940450476555659594200961482175829285535034680745081557453345792196241347979272396056391,334955235183463706199002249159411298997486867832414761455740513393720362698370407827625416919437617116913903406786376,568963797548903444862489524343336437602690721200288679766824356985714079080922138711875203437721783740233,69453588567981377546690615764567436230797207177769617518084172307565731478761407596224666401557817162,4660951429520617020313514183420612096841242388072764864649825132426969735831157549242927110244683664412747595,4660951429520617020313514183420612096841242388072764864634850951892438601946724384940358310714538342668674892,568963797548903444862489524343336437602690721200288679766824356985714078350676159981754803521743881348942,394058244478055425017420809309626719705094716162297558769254145409942059451048038945362513602752017361922335879309135,568963797548903444862489524343336437602690721200288679766824356985714079080842905712919790894059006043984,5871925420732131973168563981497685904876809062991999965474935574370066141259768697583129446651443744702834513,4660951429520617020313514183420612096841242388072764864634850951892389597298041483549916866592116455139026770,568963797548903444862489524343336437602690721200288706708145539543578473247569112004880975231519503263571,568963797548903444862489524343336437602690721200288679766824356985714079080922138711875203437724199659348,568963797548903444862489524343336437602690721200288706708145539543578473247569112004880975216126072039253,216637298318512675985471852935052947378156132196290821432211842967649919030576883694822474449702843771160766668991090261420517206,38182514110632894630408308190581654309084033458464778180019457631727462221817171104813688988156351431860998481751,334955235183463706199002249159411298997486867832414761455740513393720362653768917431294337382096902801087536040093528,2743953286622934681182226425113897361387412421283141725845426285721357210859674971591181685853111751242687941795670763353,4660951429520617020313514183420612096841242388072764864649825132426969729848982531103487205212328916366239578,4660951429520617020313514183420612096841242388072765085353128260877664270120493326984409243803201735080650587,48102813046637625124196876136429042932750819857515373765334251132208950063751874247389446111576876642657204545372,3228125138764230041742711269864462087824135915706498595926984173773256449411115858620472016199710090241025854014270580573,4660951429520617020313514183420612096841242388072764864646831977073716040672501384566085585789675671430211422,4660951429520617020313514183420612096841242388072765085353128991717664136299370615441039353304172983700531039,4660951429520617020313514183420612096841242388072764864649825132426969729848901401465073926732235232273082208,48102813046637625124196876136429042932750819844030463716949968922112067804083011187220150890143788710956101642081,4660951429520617020313514183420612096841242388072764864649825132426969727855140537426113395856618326751029090,297767274722768139061941833841035880291,9101164752265113491728479855177388533584605604495166009247873298654487675750674895021450567715559015912154980,30506011840789484884316310222448486,69453588567981377546690615764567436230797207177769614229125543711966851382651360125032381158472656744,329669071219445976476398262669708633961,150935252962367527053965521713924088158379411633918166076178358360405267018412348456167203470231840620,568963797548903444862489524343336437602690721200288679766824356985714078107316960135023607892653604185965,11062503686205093290140650945922930095686756206,1227449572302004688763025060367272363171196592971821127038313711138334009129469188786805941992511269611377,65538393181150563008048395007358173274047817380362029929200536483923795142106827201776657519900560497967817140082,2429075287860746132991294650373794800602727175134132893406088025676921223625847970020341012189748726438659240865397779050008976402299,1034939118742739422631007098841840990310842158822708685254449619115452799506311807303625582584,69453588567981377546690615764567436252189569965530205409304764425278292486693121025349067922861041657,329669314529127012710233048909237200890,38944732330706458010653372845959164,38944762046103104066183100967593982,566724053073781058146579507843640365682472886066343670293881367433268878073026803921122887682592944007167]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7054970985484878775836881318805641578648835637569696463225220862110709661467583628362917504514282395178357588676305505940343050555310683952796245111120041745771517809643494528509135942449581730306324292499982038761119769810502835575760090175214023591838374365821671882654926326083590365212278008993064834979993221071240195641338617793292727853821185422877711117195579767235919299424662563742697759329045444599618906978792587021957642593587675044689796479832064924909245997603187802206578357706188295492863073000751945064083702203803320194082061513639926896389906194233791861991112560903950281494704749725786629652168064018880281359464094476110057575162644984981797156977318142805924311507595416373357230044793931852588272802721742463883571667639258265621520773880167541524658729797989693737391598879184313114312488718778844712591820072817169950351229260192488993612359622912325056995485682358602594900152368826908337136033325044270944105182271753688375124580005919152985011616834415719180635390902714211428620438575165523761371068482925397254710084417941217873920753502873256654374393617077972441358043770698413746205968024947762444316248540348217095549310166718875986736207242743610204000688933917902856221484463102372372210160191278509838721360316424373605730375111931551893852097337113234667718384499807229804554945482985026589755408449286230251472161725355668174164465429126929590657403148047214229959385259133785523421546509201934203271964960134522083409135131142874812877641470175621569288027045908942560641442661006761284364850324720239935630051171807353052148169327393176090681073722114278248283733309865496659113965322697014980091560821383103220195644808766716962989998725849678374656369096302604574381345554317251827680866123076074796077474657668483851879324082311778053096348811547075430503860994433426695436984239334278589483310147248090150919623863697278081017403655772796522618332791216232858449237905978225728520549369094377095223632765849019791047537367527899821552689460582667270207575744272132664470335782858069449456677492356753854784384240313944744936420922233164399145514820282922575646356682323536534324273404565511555663371239757553084293511426377696643001797643488739458162989765337766590832580877364673863542137542212909791930509974216553499070932050331747182451531510467765751788263102643258001908520585066175929683347325920290478620095742353160303629627674378517180494912908216404827397123401189734187493316281933634510536315654547521949563899584608008832830644814901001408123826745916842427320112138407562963273654556202771836075566067271215995623147882333267190116564925188091610185908835995726415637385848165230318273649853748363045199466171415534805330464375336523260399413782170706230782000338327187219080047763296706595371872378423978125255025501885318358649505808144105247333844489900822293216594500065723028376739836416736738034786667516510016250760202892587746673794134323439020162393066324284028176764459053340253553570477970468735843942476780589892817482055637007294373398550953641122708)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1075146929833946601983387374888671450169525093424488087925274100063615918235464976526675204386637123528714,8478221260739914251305006807198173370628609614932886402454013698448004894677721531577523524184080,329668746621658108987397322946716903441,4991683760158784794366862731282,8478221260739914251305006807198173370829476870465260186896758959990650249007807124583202406115347,69453588567981377546875903916830428976054962326559196843104977851287391624148341152253718079966652436,8578357880238647214931390148965121857784213320951233227513814221542061168833504487466331558488085,1034939118742739422631007098841840990310842158822708685254449619115452799506311807303625582614,1128900803646213903037069546474395068045107533707434337328151731763224716990695689529872970246350358816791,289786957275600185283669053493686708248,131243521708241455376601468487617008656669663644859667074490477830066966481924443876012368224082569291,69453588567981377546690615765230030876240283628065206324632233545046671339127609002261272547370838186,8478221260739914251314054168691896997707876559099297304072054107607197464205322552172571418273963,69453588600582905957958332984206794523294349748446832875004990347897918102552870787768517807839488448,4991683760158766782167377422808,4660951429520617020313514183420612096841242388072765085353130087843892134477289425046875036368657627503241691,1829384642090011897231012471076603193637947016151038789365564720131177665077417775203092638181,1034939118742665313884202110377509755304744133425748302627963227779614828796491591226690218470,33103120987695172142699989531634152,8478221260739914251339387001185635727747140851857487798648652404019588685885776490408280812792297,4660951429520617020313514183420612096841242388072764864649825132426969729849550438572389451858076660140190186,568963797548903444862489524343336437602690721200288706708145539657915343024233295661964461655551593523691,8378056120748948034135009172193329606286096588134625432164319730520544698185014515004192183134700,8478221260739914251314054168691896997707876559099297304072054107607197464205322552172571418274285,30902437369126874474837079865777642559625348808252517921045508749380823761220664404462,69453588567981377546690615765230030876237672255654591018493168531360427130010523465919370122361940463,60127351070439651250991029225678576185222740603188550305600662519892101484835543510586057349136033530063056120304,40888090232356409448120391743092199584654158670949067560515199387054155715442178516124513210840216575502400465393,895967350459689665600523602843142830851592888921529235951236200595683160899898179873655538610852182731250,4991221952191944512710008757701684519611103353387337348695703050177509242607687807144105616557643622523185651,895967350459689665600523780708839813002700431457551421455515133753736150130675830073138218799945199233524,4660951429520617020313514183420612098276859553035251242678156449185481228249166394630577269062054618146646517,40242806535669791468534312994351606,334955235183463706199002249159411298997486867832414761455740513378747643620902328398258613591964076152102048137062903,492563259969041623048118511416759078330896878778358079446319218204647175355413481737387398200767368525706312670095864,492563259969041623048118511416759078330892355428868083978468115246262417308169540931470905212458234299984158545521145,492563259969041623048118511416759078330896878778358082738131801869188754803122827898258989467500201289757435784964602,334955235183463706199002249159411298997486867832414761455740513378747643620902328398258613585918118816398001137887739,334955235183463706199002249159411298997486867832414761455740513378746181985324411363221694303770678424641929706842620,4991221952191944512710008757701684519611103353387337348695703050177503798089817091940567862664132723650701821,334955235183463706199002249159411298997486867832414761455740513378747278245492995672529062670755897081347134153927166,573444107586085861766989824554167736154161564278296932294809263665709723606932001935951317137302694767103]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2423100702857332940711739203592284745916013073656781169294184747307940841588577002972962905065730383597939826150792647968014387912492115974659576588957024288750971367584526225846535701084395609199273680127567708741739655170466826997190526585428274420910547749086703509284830784886233139722346756001875370143314673233746609430644684162090248045926953314080933996215651490275105213061215491110324686320196443842646946386098310415937258009606882846844105403051057842870803499207793662851301758925311022851001840204529533612918374543561909466071876599724492357393206461399340941348312383637091045402800477028327225783380285208625950532581050131620906613162666809856321888242510633841218556296972997179340483539905644073615337903000901036199286657432903784769182803142639402232136478054127668188784354847173739110396535901262677964897797103360971078284662509267973927733302232587817927624857143477812521274852605784372896079079744707925778532367476108667831825760809262697926869222436099932347612758050693513686328108755544784873833826763198491966920812990284458998424248770900695744551444245066136542742695237588836725306418782779887039583565298519818837639566186538606781458046439070398407352282953562142867938460346718928115253007220738164667216204663992353010906757335139868602202214712540128531030633176717302199511351957555730831915874508786378218419504159631934648642323380612196869956850788751966092747805709285652103463125795378473886917985389002527556554443847668160368766797752054126268262591230873125086602071111707993224179653287094945290678796120741425929649397393598830898738320691731575927437186936615098677286210284871591686971000253713719050923663127130529352583784741135261817634917736040950064383426521088477456367399163786461275984266397352779974738892448703282001315810434253874934251364557307989209263591733885215177120178756424696344566838599012080943524040402174909387304675323067851125820683419948769414555650136811530077389540472522251029059289617954529249092791961286694346007573653232175772706569229079276618703637365969002741574117439135031715556841353009028870072702453644240548190921977376350572689839032545299682340055707813323082370975630969110082406239321838750443780667358789771395836959535649240900625949132536105960242642794226577454427894990881357030468518998258307108231668269889855525280695871648947642742285667752291066698391847351488648760930734455051324580968140956234549756072194798634723807149018341312150305665125952630773641998584968738750345431505443829386287869217058343287618614110087002255240980218500174188734201868393347378325835585764894686176799204939674986861059439049353588420217669329307916686800478332668289300072760701564834820498501842127706802421374307079623531278821453899891725503910383946756472846468843369429741567764288381434491847622233046142423090142654463222117269857472901603637485163119004108216751190395836572513610274584502753091123368945250211251725444294905407601148183106806050092536609131520249551633644256333806791784117052282433)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [40888090232356409448120391743092199584654158670949067560515199387054111113951781617177131930944575272147803548160,40888090232356409448120391743092199584654158670949067560515199388881880206758901053624797043713000830210880416257,25962742157029449907472015451138563,7339764534965777740599489354513269912156043516157084998923794147349989048065762258404060728767364611507857924,1366734840804053956537292051786639048026629,3723877189607818858133502339590,60127351070439651250991029225678598429064008231062998532405234482410412725001378301759773971351070816584041867783,69453588567981377546690615765230030876240283628065206324632233545046671339127609002261272547370838536,329669314529125802308349581039601461769,568963797548903444862489524343336437602690721200288706708145539543578473247588923881950689521987122997770,40888090232356409448120391743092199584654158670949067560515199388881880212203418924270680776298537245717028776459,5659071313056983831223479762338427829140400478243720721502350589916227751258474376545710946490406969278170511248143264268,610791223395184869629294092685171173440647715321028200380909653733153736690325611595183061691799363680145120595913229,394058244478055425017420809309626719705094716272765941885618185275055718922255353835506808199605698741875018513361422,14274121330313343125339654678985121838117857808,5659071313056983831223479762338427829140400478243720721502350991650738816006043262036234031781057599828918956946352089617,3046582858290833440565916150471462980213324780540161053465091363775452772367580113723505421680639360990244850707093105170,18172642971844177556623290299196262461577919657813876457537459453294322418641711540083600680808783423761204426072722212189286047026358804,3772270186660995419291635725781982063695732515013216618349260737319441675885586965,625581405146113370649612333487943129005665882595528414004248471528164870791158028010718107319519210221585434698426903,492563259969041623048118511416759078330896878778358079446118350949114801570970736475844752875452093151483463565683225,9321351819491236741645194638811734427463281418586263967624690880750491094463762086394358431422783028937730586,131243521708245434812425216658564371205500705535509463666146082915022272245652842625758529050898442780,138898899244985976547728974453476153853642951108647088598888732762403616147007800154682240462904994333,38182514110632894630408308190581654297323457643092089771088698997902856999923647255212299950721736036134699510302,204715715824816203021845010916611598881,343611360027686931152521571837562432035,8807939612278115686663747972669693004218498956752826325328607501850931497173807167894651283959021418095684133,8578357880239132985905971322956625445102674231698021500150722515314513886340967252590323245885990,568964344695389652982646557433357264626607712089978044635631056864649798921399446163686409526512441207336,8807603649199690563447909375132483298802762811063228086450916427976703257148563076075267720499001418076760617,371894615992583530460513849253794352942240316066884863961619253445683107286598496852314935409530769019179862386125355,11285489353472046237727025467569829245357664909,8478221260739914251314054168691906871137175676758182490768243576767427655773508200531044157467278,1047162827177569240103929326727401979794183152983319269121286787579095245968296480028668045967,568963797548903444862489524343336437602690721200288706708145539543578473247569112003552647491238945204885,135618023157807479528903316881176069682123208536460392396614321862688414180164208957162624923975395990,4697654129345215359223824290261176671649720014599782405093616359085577297240741264463880513427642681265334936,4697654129892361845431943840136107411132392933486201075508903488151757814515017696497005690397133644392147610,69453655358323932248858222342939011355936971381956885174154485392010302425070007882404900442508208795,568963797815958862357137024239288657639524924876270817687915941691966505167885411572720303238862984030877,82973973315665688609880000189876222291650112545370710680443033301908138354350377390185677750409148787436229339807,16588297037752119720428458710902016339178339357228050039110205062843521085743771074781289935645350,1307903432148383459146290374843802384408771107372559109202712765096456052338003578420142910409,568963797548903444862489524343336437602690721200288679766824356985714079080941945752503769522119901293514,16855295418735053122427074602484118798930065807007017899668674466170585505486005457703636975070159,397742645635668722782940115,397742645509565734193310682,397747367876048603838524384,405140058720791372295874289337792111087785153407931338333023411005060335660202556160229595105592942637617557125835751,1034939118742665313881110128014147582727973362799448195225265130960082495619778780374428134376,16588614820338510196825664353796872480848227656614759837879249032396045403101886288609394596883439,2756256404224104916447519913838817491693123020761168734777578473671264128784416331005838924723488984433331888957449965430078114475004,4660951429520617020313514183420612096841242388072764864649825132426969729848901401465072598404510348099038205,5215247115260796417376367820194904819241917325689655007795698292161165591403177478417210818657760999209115503298491821055]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 127176265516944579316786206015968692645820003264963139262963930132845705501350260853630307348514412975687956910919414884611581787010118104490363373621843000700156499578662568982796643885744131857410523555314665802593044204832491527760098765917992084446710633506462817493407251227049458871136282246930047189007607608507195376594117887035954528550723902358541103205961925398162308385112632139373678601205907646521797935443622270830548391511182808908398807914034426656971519645952170404384205974710662422445336184371810440679514410333263839835036511636875155617325515062766447935263316326310641288497140084863504438628225961515242355581247297635994449786324301055190118157672644464253706515793039549139219343871952012498743847508166925349816879522860288720445409688988165414595289582245456214378177571893365970050665314759455653900968598737178467714993473926868348869881075395643477214297696052693716254948152601994797581745284926338868176797810877584584671093109371326157137768397946663697662369949176700589317179428926829304518454232534544143544015980738167661353062737334752867543684323494712473559316423797571873132814467140633127614100401619348332303468439494281789959873050268816326008235172842645666877433670696794026406560026965340930005406712487307103549812503555761820227526832052575398964848886333406349690581986323166157297390434866897661229486177131671539281650481522692168534202003567799738612382069134169142110223759239047568974580811774950061163965497131339261710102641536902437996239582536219294497428381537914235586889641084457772446730322571351602121062403473562565073441922143758643511153903741347365680997874186865686846389426737836820274209514305113006522891428612857070333951765768298460977155676677976369018355830073626617645050115845190147598396361980660764631591535949237960108118845531740222616403754318359388890977434176141481981523314431775079667280934358041275451732193049997384827685302517946189313209934541472353365491422828036093596967644131085844541149153912367878275199275700909110468676867043916413337606132228900313581332561256075730770578953918180712310574500729904104601282617689992816592903333001798430398983206240020585421566685525941371608585886941970331406379827507327850372984300436915615794800455374314337594898364803739190284009536199159824491158260409376400479875757707241854200570240310193340521857266387616617635040398918202860020823922920759180694379751891033078481976244226420381115798433157331407813727542892064465640824186893870991910973090290570609673371357158827007599848377075450551458327043684427914545437738406546757700160694519057095702716069226888699990963591803449734458814006202924985558137676566963260337263374394449013305677320583342707183767840772843706760171231712530162911944428108528648461740087864809553610196565523697277534821930205098738275312162001081486110123002243136017905922568848697328397325453504171599092880534563512447905350677801016595009344683695861112035758540088219040373113825320369677996890076866583273098035595045199204557950610446031130524598446588337688453186)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [40242766921588976751982916153125899,329669314608361218967845431165408783382,2700651025271695108202441393321888502426648,6037057321083417122004543085959436164614161742212116206384041970805924588337409446921959636785302272760458296,83725451875783068585763343056425743986456905781667438299662895708078109715934809369971015984882049825924383353913,89959164277962105304070459097019552066465874854199163118380258902375728556309531358740183604508339585,736945473765098166189213590501124243094336255616993291919580540540284688108997790778149350570643769372122,405140058720809294081567400865049992072673507275242573893099752731338921241556223517034851584411834003945323963198975]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 25736965406089630441564402289181452121154885884096392961252964590439057998121918073211382461667608433416282862941597319189220427692502001756974153593912769894017334494907127747639339007532980428738992935071228761704471617441555015404541409804457310075630315306397463122060482966909061436569847672579245375482118280619909517489148135486490421289974630638210099824901547391451480895581448575488621386561466401743937765729538675582235670646730416226115893322222496085431025108885269370883627296047986175352218505636771680467124455789330371194756219964952891688312635139299133045599340892666691347788701033171362726521573094907184851391735193719784201744142723569223126728213420341343444952405275321150155991055916591202090068063628567445656115866328227645995848242258887638883290551510405060696452398170949935376635525093033779915829693415637220307701638372518076255310073662881920586169493855419173573142423496157914492020661953872782836463468769202396521506359057325043862479461584816045639978935944625485639486574390919836405859396824057233745817243830836010004902227946759323854525158248193151599282429973122364220417074557552167993599671342478439809650899474440566092643764410285532204892516060576622164265212801310694925986511327178120436800708323343080684377339848499354833076805728053233854877201838454485883646113541636225174701014368706162758085737464949011318821030790764959201779401750882931239081345174943036172158854896120734148359945225027788331494083253960433876529148471878008847933254481807750668864196121465126078065059223530207760180300873151092704983535771724603822543486203965606096862992009998849024733217375841735999367459091137775771368059924956344729404727020939677209528902120067699102472191363547037971007715469281046628784920049467459589767688394731259710410435865867369324584136997250892635844206270723897351277797343942027877407609959142589167128066483907011964189385664195652584603551827787271353100647698061807423611593406688075266783078771286404318433357907329955820473056996271068032937412311019007562755726657334565723785414223995097145440842425606965051237598783646205377843010939059529176393961938194027022067251535585738832208650422184651153300272926133301122616880648954541481418268517675516830578511184472836701416045265376385732557575337941166633302798413319250826732415384880129061346971027056545109956971304683590055181766664523839997839780118746115607407126846109455620453856955028259670504335259941579997680614274139614950999899524589564622427704685724577627472035989716757617100117002111112807352879596791952345213185983286380347164143741960520542075721289926033106284632104911803044769311082077989165134844864466728733047825706070796520698252028820470152550492651811454044401814937623751396759034796515250251609837381170878746647520022773219934642057765943730979210552244470942965153)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4660951429520617020313514183420612096841242388072764864634850951892438606599752566648694038428270096761859598,1340496007769735236526585505858352434985594601671214089212891012286126153134216965719077269007,8478221260739914251310435666011100272753479497127834913626098100647234758667825043913571496472083,8807603649199423508030417095430777367260165887911792461681076492014836839618494659671244871170038290832272916,69453588584284628004404332555803396488354614895524205628324739064529727708142389221001635625141644821,8478221260739914251305006807198173368017237204317579861953804381351663268084350200632439734382399,69453588567981377546690615764567436230797207177769614229125560047514954757131581429587227399428353908,8478221260739914251305006807198173368017237204317580263438009314888394972828453612815827293286367,8478221260739914251314054168691896997707557788053079615285371952824995830714186348380890102607851,1819044632190196229845800698052678138067191413814488669653726135102867428619615505053701539704416981199544974020441336750858223857663]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 229679848686790035205908139039273478146565456180530399555871643439867038780078750376639747594950410376522302110209888345950828474060645926284502411141696958711392230763023020426030480763836081652463615078352739675476733913173647033138470605474775808517420836375529150781725630618957313484453599871322059415701336622428261923915412406825371551464635706923344199252340699062026652826640982481503975821343647702733175916494495882601632466445880987813813403833499945792519715464264845481630738008826359007302450067552949907189660353903771780543903159778330134421450114823105449763674096226709871578809752666247530596883658726279582178040633823000522811086802150042119896995327825662640011120429841186942687223289683961170609577461830739494874907742361035915615975120127058199667936775573915180524491102954008715498965494050425986543693630483209684348638173398082372247364159035637097080687471647952554952173929806381413807782207885012362977609234257724180296079681686313550675393338768560979021426741462454468238024015689415298039914577471739295634614166661928921656836519266212659751921558478191937610424294483637071361641392974935604714870798420007616922741450995617359222024468549528325423702821268078373227533863271886507267009891969979917622959115286980558675908253643202291149234917021188102013297927624013236076934586288413022831352629380134057554285200603635092332043975778750344587950037827528439775340854540654112751695741493242247576868900432932083587825339310696060402858506470629814842852242261030854029148374778904554997442304637579566912191391167312461016137917604165746954865184357016319935694216026464480452680681358077758715358217417176027201889489283345785290527959136483238103718488590583560474543076318018329010857611387554326893233420545993255702463586377513956189227411288200078551741076685566186240839308157326251823080843669628772123357937258563876169510197717708754680557688555097527581534844835754823149861345605895912962620970157159977798331246132990959938599250582763811945887514084939589105551967996924036188433122368829866217126548597449551509858931658172709079203748140360063905824512354089574523075936275264138792184219039264638554971725674596692946328998132553580850886129200050799068538154885241696305514451700448071482281254458067966689458471795067842084477001560591350369326218025998116956991445566310451994544207813566657400159095689292188957544593327399447260205569789224964119013453562783295580572374976374697585851512101155339896774634423149223452400766272105359955410820405397152513645815892226397525359903936689428046232258267906703377980417351183524102477650913208407960634184734846332179455456410904732860480701061806189701582575963605820908724328537877145656957561242002758605533235832974660819592823866198232986193182263279574643844089793392280535888438408098220026241469499785837863959315141332265963372753849693063990162428650050664158377833)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [312791155594311392868219118861840648221752297044861517163434574584601282721150410615080349378182404644873528351502438,8807608129509460690444832490163511098345421743983904780152429949135766592867883418696442526248905121005154408,69453588600582906079478890274160891604915718036577140272805756025938381393247235813887573302968430697,69453588584284628125835970562842205892228522117855093910171746307386712182380594099584667072916992106,69453588584285623500809624720774918251523030818354884813375905647373913579764034070667799091621245035,4660951429520617020313514183420612096841242388072764864649825132962225739533121058203581235652181429913235564,38182514110632894630408308190581654297323568111475206135251217624320672752119819511756626888537934971732156854381,69453588600582905957973156185518565834364046343620536294424017236956449361826656780687978194079428718,8478221261735410656624312096003586369074554923115191148331817654502525349397353109961175621283951,138898899244981997111905223568651699796985654260775806676932782093254787491524796348034001796172198001,38182514110632894630408308190581654297323457643092091579212841679617655014706742731450622393292698911047575253106,79967838809712994360201348873666767720184080667618547722755556628970401980922883102546015339272034693795436146803,9780047062379213828953402787092442051994155804534751000296843807599927562794572279086917996136214108756357236,565470896112233048311931796908372682906812910814500569994869522327096032252190466362584784043772063862,555080186927211163630800989285425943249817310661947661659264955890694111063031248471946520319173439607,9247955383469784293679673724718271536527854566113371611580849623032585373923605006166694045674222763932495992,1137860329527738857577494491634136305756397379887386908698901183510584000216229021299726408577737730142329,38182514110632894630408308190581654297323457643092089771162330629093149148823266870401241711421658631635254489210,38182514110632894630408308190581654297323457643092090173142058940408531852415657092966362328037248695107024171131,1034939118742665313880447560364855688604379626236669600781829824498754138510483178048943403132,4660951429520617020313514183420612096841242388072764864649825132828421268341937339161407554582375659263340669,4660951429520617020313514183420612096841255872982813248932033401406332123061339106341937622563690200940261503,568963797548903444862489524343336437602690721200288706708145539543578473247648347422278575036172362428544,4660951429520617020313514183420612096841242388072764864649825132962220295015250323188165821658462521621852289,4660951429520617020313514183420612096841242388072765085353128259940994852845222129049103923340754140279189634,4660951429520617020313514183420612096841242388072765085353128259940994852845465517960720375469057674479513731,9706655106667531540581856518442775269888665724881366004337240964739546030759740765228677402562799673788182660,38182514110632894630408308190581654297323457643092089771211367484841736075932831219851053902860953856055976243333,4660951429520617020313514183420612096841242388072765085353128259940994852844978650998549906831503147711705222,568963797548903444862489524343336437602690721200288706708145539543578473247569112004143105468571121201287,398983495252604734918955689322144671430729683571105739602747682088474333972423861927946715515714364299391939467391112,573444107586085859280251988557271659286749629701982255042899618763017670787294791420445785521928670392457,8807608129509460690444832490119017079675425747699397987340172643224560279278391868046373253388052691870134410,8478221260739914251314054168691905225632618355552140335799061019416922673037642566951180808859787,568963797548903444862489524343336437602690721200288706708145539603472158402344962287968189602019659591821,1034939118742724601243584722368826773224761046770503466696412417123255748935558794423031672974,4660951429520617020313514183420612096841242388072764864634850951892438601946805514578773655428144261780058255,1110982845708758872300775971913211109827644482344995879776198825032903316285202898620159915413824291844240,4660951431708335037099797403588976484694182067628039409153277518737829491038546350253638420695037291209535634,69453588567981377546690615764567436230797207177769614229125543711966851382651360124924294767415767187,568963797548903444862489524343336437602692367307472320426273608570108901740836590478989948536432403525780,4660951429520617020313514183420612096841255872982813248958976550491787269087492127654559101683490364781080725,315254232085266469053586715219498339653109569107293603320888063261729797555035400592675457314761788659877773364539542,312791155594304672812304860697244912003673765012210399405361787924758753874452748865250558377391643671025948517576855,8403947892785170921986912496381516942631003284001459129936072763114262591329863422962010525990254269513707672,1137860329527738856084674849932184139912584273412389603344123984297597611827538504708252259918696360816793,4660951429520617020313514183420612096841242388072765085353128259940994852845222049817314041159632713920131226,625581405164461359577532905580829696168082578121900933917594720518065581506253411019425985784079358646466440190865563,9321351819491236709050132401277901781577493327066042060062451638721563619996026174621445929887707630376431772,8478221260739914251316768045783396596038141023989092281134098856425232819871935239123711819886749,4660951429520617020313514183420612096841255872982813248932035229309229404693325252890624656813604563176239262,38182514110632894630408308190581654297323568111475206135251232598501207283247721364145650756542333808738610294943,4660951429520617020313514183420612096841242388072764864649825132426969735830265083595403223725672862073335969,4660951429520617020313514183420612096841242388072764864649825132917624249136059811920509799106884706901274786,8807608129509460690444832490119046031452595158408476775260773412145830815084522241788384255727491417402093731,4660951429520617020313514183420612096841242388072765085353128260342446385355758401298112948108767656516104356,24168796268960708408124801532991855434105871522294981893909652226819406013332035829839028296479816908305106024732240814547120743239495845,568963797548903444864311035829410562264194933346600683672949821387873603349180789814778823696597427269798,4660951429520617020313514183420612096841242388072764864649825132962203959467390248486669509976781983542522023,296512525733179319312382894953692182692842899569513585036515741743554988686590209862181705198307702643244204539657750258234011816,69453588567981377546764731750807686380424938555924422588378441172464885763465958933929174671361683625,1110982845708791469352306451377766558646452759606638295956888955365429464404549471641563053298309979549872,1633829188361901232949241684989302890177006050359108909304495236993157060300137451409486491874,2867124607308856896346880607796328724075811242650086139789848372353140700634711434328773082490785683435772942187598320297576128164068,4660951429520617020313514183420612096841242388072764864649825132426969735831157628475925770347188162937336040,1034939118742665313881110128014147582727973362799448195225265130960082495619778780374428135660,8478221260739914251314054168691896997707901079027951158293787841159631869152260451998526355911025,10128658852009971754135742210678248886614534460037345556590700614304460437818070576882462425821993347882004850,4660951431708335020801022855225293917185040018989059516069722329708305262550974886957408077228722486146871674,611519768203141130398300379663084439691138017693321992409977453979447959905038288970060052820291810865583,74648409204481021833462943507196027266044924066435191972891402983338017395963640631283176411320398260,38182514110632894630408308190581654297323457643092089771211367488861400856374587285484231631466326002551274713525,3307908780684068545184770798006,9112354639218874735530144471093265047124624519828514645177351068488102355056754745487750173143540,69453588567981377546690615764567436230797207177769617518084172307565731597603651367621172788652519927,74648409204481021833462943508079693449477473939905310542029555153563075530073223070180386953345741309,38182514110633714949733779157939532253631872238297346013430879630700713496443884121836972216130659148137469424127]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 28281678719825737465206004665286064168643153845148977751535305525744819627065759206487125307886855910467150188411439113463950649128479421479128803106609575771876015568767886168291835226530739367956753597233069374369357904195627340095679040401145972303343170671438376110947941985163452704755791898204035027749162437170104346299966930576770816188955169672956022987109901443411711223503150964148629011173963558987175943494691451033066489012856723030303248117393226133728636129527422612786409388467818746822083039634933786367705753006014911293716510847707470609300818651123090184259930320485564888407954600864895352210821219067671045304911230014233750507350538824188263801483635921585108865886697107333328924792697563684657049400496797395552545027302704765216432597677056724207664418097312180524329435128148473750867084801459038346729541604145443946752329838014145758947813447973327401209984969506740240745622715796315628990681489985275720711174269978758081876982514908513425522752539506561494784908053894881012908799591063457592688193752292643641247270190939141567538094176161636001568495802371033823137658661732858767633912780838732359630268144137782217371210645654939981622294384609488153874985671365314254598677482563736704483118185050915180690976391043619166429983227173704638322309524287255656436174780755342228748166704428013637431380396336216597674155649201551801985121393613202872560085863137274827182371402994894993900478437611213764452394916415108923940075008531062006666840274561304907934194758396633086117840863900010021652498801957002598279905123735983527968879006176201979824919711190134895521212430454504510711165695925868099746746477190877777541162833325960528513859489997475737198657347518822351342907629574331704836311046740871892453871280262395255419581882932526831438733450565014472326266022823950164817598405081821055648682893033146118976931944209689264867812409620265807525970600029652622029271663881403848289112781065444849728193335649342723530310368061898795482069380469555194900635417776627774921604299623630698368816010885537702656842292236492026951362417642653623907846778439219089511352818649815862325145060459983032740716377377502375217413565195055653109060875421667409950090885476065216046815830851851899782459796200620406762387184991038819594107363372102763624308143119512451380522715500158435533887607289724156638625110502230165943486837671279569735686509018639597995788567640237181000323933379943983846289310288831747363445137077090246379352610652522522881611072277147924465174933093772876023481475357336944144945729358540358289961299687085950990548915225005623467953861393881847325552565677985463818300536438409034103083111349710289833566126748708526352779166001513963158755383859703393544708128959447632169409437533052872904108882791358401842132824898143645707215306160021951949503754812393541976047430606712463203051074418829702402071150426245396937419629458639329559336381623037546566070186685099268297495497266373632723355253468523013895899448940768047146382979545048056895582252454462074338761933641719623435621674205251920652349911464917445278087315637813099779889907131792669392352214982237460811466616340284213863727966158413497492)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [42723304368216444251147205183036660279230575970932609358718101486903233471668200180684820339413507535765837009260850408698408,568963797548903444862489524343336437602690721200288679764996454088432446526679942142641916942928220107306,38182514110632894630408308190581654309084033458464778180019442657546927598121166200431137248895477785591789236983,69453588567981377546690615765119602934690027669421991240560210166412427833801721304541302209336423161,568963797548903444862489524343336437777936957157623442709735671559619721274149580207491096499229707842299,4660951429520617020313514183420612098276859553035251242678156449185503008315140454608612416483663337104716540,568963797548903444862489524343336437777936957157623442709735671565064239144864783745244990010128580326141,38182514110632894630408308190581654309084033458464778180019442658643187766705475507799504234114134490796236321534,38182514110632894630408308190581654306370156366965179849779497697867440335727185971749474722618418131519871759104,371894615992583530460513849253794352942240317502502028924105631474011133748545568793869857590717576616083734233461507,4660951429520617020313514183420612098276859553035251242678156449185497563797269808724879830947247830956356356,4660951429520617020325947871570528246534979010009842298585611185861682067402149089079612700992018966506484486,38182514110632894630510164963905767400137897539996096764683396043279427255603833166424689390647641400613686850312,8478221260739914251325814302755061923805264216218024480926719685804888945143154889462644417344268,4660951429520617020313514183420612098276859553035251242705097770368049983673565799915756378137866383162192683,8478221260739914251305006807265576530113406156623002310094635243716915649043282597945649307693985,312791155594304672812304860697244912100016402091743462850719274262599245798273526851515452221490134154057729578218402,371894615992583530460513849253794352942240317502502028924105631474011133748545568794113246505961396661171101248893859,573444107586085864751232799886683426199276818794867522574299253249351613486660186872303284980885863117732,4697654129345215404044088389617349773993137698099627059991930916479621400310641054126601627444850868625716133,4697654129345215395893955191333759949970812780200605217475518116877991105324206687287072436356615944240477094,70000501414317122161978667359971629518927233139073814299292485992665984438897758086501783089260376999,70000501414317121797728250067647469191067610298075914041555938846259648515479016706667442146684023720,573444107586085864751232799886683315771335270145846923618205456816944374268916632146118402380498282329001,70000501414317121494171397986692362909324155255830308646230066310418715903409747795201643038187303850,4660951431708335045249930601872549120828152951998150500340221685975685091315123506914801207156730748563731371,573444107586085863756586327067107381055144253455995217294969773304730620980102063367024012049733556220844,76360477402572386522163112148161223278741727459529653576265925130885120266480582509089108612082351025149370807213,70000501414317121797728250067647455711094276722756016708048395336444311696906805436381201594878899118,8478221260740217808178799883545030226703821081221338216544265271328229802901717304807948546061231,69453588567983864284600751262747879308315716609710465804230954862548179843069711244678751107162420144,4697654129345482414642313098729697162821995346833193618485332667015900850306378279880359889614536242358236081,568963797815958866335844569481827923549062532101226791456127348723376566467358242109579540833484742439858,4697654129345482414643307745202516736106292631356153684845636245809952035925922389261934938322320757304177587,69453588600580915815080215818196698116592978252126646494361287388696299189642732647816635592850125748,39665940690084158586824515884885916859294162260114926226331147996817804612557061887608547952718400368627967209493945353614275,8807603649199423508030416731121073620620762030277535283977306865213430998964420750868573338217478367310099397,5124464892984432004550746960830790503341138879237039325633947131262445120842298886324546366437180735093539382035082228687,8478221260740217808178799883545053264169554248599906788772181465740065451409890121979373136491473,4660951429520617020313514608520253546896617563989239350290425325290377619304829483306762026049678357664216047,69453588567981377546690618480432257674420795177153381601036671771537524100963881382802232433350652913,69453588567981377546690622098935046340550897729380306806268833936341090253572544165820269671747793908,568963797548903444862489576234475899621792954199083473360243246235101810318492030268477829416351283917821,1075147476646595198198100300766650927639896388715830918044100432904703988133198326093151901482118119797758,20991059121181482437643886770299677906833540950140598082360463052121881094867133595809931742513306539456309731243943295824895]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 289387479841459745960656899493414179659281711594666295936687124862982170577256821210107585056934376450432203923542594249561563953954967298592439577724698801993418930588688868117833048504862168114099055515213766786333002658247582298256221134705098873084731282716857759909975655919728579597199656885312862691193583284943191662822654510911479305438550207888446040248524749954241526006780604192698747345516569468226447144980958446831727239449720488642272371658442169212834194807021381662690422604286491870686242734288648516825799832242565335512085966191380978154287456340561116572704185582857879853202562188573375691869768276261191224950449060610857019911659624490077251589368897328163077023177322981368243289190560101169067815391389568324992097547617444799241654420509407112341202272703321632315894336402755358939312426991144456800611589577992182344107073572856049972322483238703889932878118948983549449346513382020183407922049049405998566208884946248033066317793718466719756244490390084116136208504574621767665673652906172089784248896936686135131390895526990221755176825113869786840602995618184826579551102863143641713152730998533565099707995724815831364513151888357891812166746686653939556336918875784554196478530974698149167777331072873376711634399654310918092877661078355765581819312629340947489097766331908179835916355757571954528229639368978104587325225340200948553364096413304631127895562120879333051677898441773651470110459832233944119320523717592224087548797084047063169080117776998648771428538799405926070809811581171309684510559866004120619577579114092745098281950801418733340637856832689261894993512340530680667665874216255586640684617993152596791309052446741896752448912620167942486643748621920169736977559088071003398948194357772188477592293130088004332617904454694741066815557902289661970681539269403972394291537671736653401534075375351147040435922750992608326318164953137818976045653680224675125347571299028108856132122450711045427373504648393723324287368924083155760323173814631646623363695019564901787036516574028125115535737136850846018450451676545873839300186500460204532086150593863734120897639091048036693768897928597691610078148973414952737524435526007029535775919672257548822261678334896052381042511971841914472771664806300194016684130159584271107062943396671364994638985933812121820026318258442006515190736324771822588200056825510493602195930748380890700273015517629863525501205822723281333624201077901946535565625745876624453411525610831961352202746449809828606322063841678208775976146863076290037446543646778158226658169379736389290308289181070888065663884696828481521903786889268997546807978760787170294685440692389075058051950152830500738909038852238062519856066699617379422441187696345076797038041423695185877651218261570478710000513895181559872829551261364155093358569824257225314788716167596088013911609232203045986013603097814004633122986980187905451602330066645435079230322011928282636663474847662348458125311832488919228790402889129826817870475063646428691158378451437102534151784550869148576097965783814322128472053)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4697654129345215379595180643044212365620678546847413958656434519934107850933715394768447443711760794556413038,8478221260739914251305007580436407023993029507980994483187113517619761979336161782609671526397056,1674864454005292890195101537429221015338513639036317977702752324923221441579716805112257635369652940718743688638619923464546058089602,312791155722771952282353818044644647194661365886636908784729268598073884806482272241566830041062137632703066243445892,568963797782584064920872730079549038084655271702462469708140140100732598895853211282137719333521570510083,8478221260739914251314054168691896997707557788053079615285371952824995812580299054161452482016516,4697654129345482414643307745202516738756671068310398781779761164984677888189842783153053537794654473684104454,8807603649199690563447909375132482394177065636302526622526071858424917880298550584954475780121673701802489103,8478221260739914251305006807279056503446981476520335817687154361738333389893862727773360610194705,68633035741175383084947004029277463915544990036324472546661386107851693788404135964428661774822257938,4660951429520617020313514183420612098276859553035251242678154621416404756679293714363107642802345587991754004,72151925796941501976124067759419512561327815782255229566480833784999909571927653867668648210538878629006278767894,8478221260739914251305006807198173368017237204317579861953801722652193633192068506331721800725810,4660951431434928659831789404819080937712620583495327947214130932238216673812062687098898721754473889905358205,171958756391341876939593842593560630698535977164206529867516883934746304311856191060336008088521838665105167693967117523880097152,69453588596506843862411242741034082583675293726992417050904934701809440961836617352705778063192995238,1137859782614892520340727369151773254204545945034792794815343157900974215498882308280618913936261492356525,1137859782614892520340727547010231573941312232428204262341768719070757665575483969626673222396068625495488,22310106575693914436775719301695849238893066954935039904653706254649042603469673583695121501923698340693957304644806720261438831822442546201919656408871305628977954142324346843486454080915294971799148037872168299452123575030663236229762148397312872270420131296767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 103369907136866353086832196066865829767917021137130507629023804927729111661324152398404315008754655947391937611546071059949216187977794868511093090330554343722854036296610679341416078081844766727486430616401598577954815591310454766672722621913043251095472761237580134525081462749292635398940679030366189874862752851667888448861615563451342495610818535352581013661137528387096632615252349835632292591946598763537198070864427534342983757919092071829111520871043189519402057287387782710581737030406335616029070275131151654360230429300670552486626799603294473775632399369851316072376698404866046646298713203013798320538405395693723950051541520226790917131317205652025519937461590447831134221351497073384774398209473725754024599181224028076608173913400558297359377398238164218993537891202505902928002616141530077480709648043501061448993099524071756578918932040275421875783308528022939810639867990958078273431813806244714265841574408924656282309935583493878226936842884494800829354415834953458470857456731620150120377600413370967627936303641384578475872885377974594410332281681559995190192529769849374112995030131556414740493831098769897475410848939453611841379327595167037801378209302199789016633722194566730418533930885675375381524279150227355607701980603098840081949452070690204026924927626486000878678598395180408404743088739930943181565809908376664067667753571119149502102141427532415998659859425994174507438064659154331202713559503758028514579339536245192963635710208755029247275476163892434247802359800322368604696383573885559342409028697533322935407087505158865972773859723664622681108439984879606347963589553880767942995642904367746077568526220017185423914094477707145402845860448170174420520844589637437140004643098310763039363862270094745196561747683031216260982720710050525567806777797111837099609576848702228662583997953542928674896562281696497931124426667337304655879662247129575348680352648227159652218019219209823724169638219499589482942312153874873771272422472310053061716354929522350885672356958367430317715529769415325046619691753748628566905806095199592227336189556481908264536914054685618370549584284891549647483393069185547104377915705322546683351854471966797903175678537789897135005696788734401369803239753325908926373147772057695340508835085624549693279631851200447468421928674173893093837804932440224504370512014377670892874861694936371253772766507481775496376592393169851102473780728197898115155357024753367767263596810475312688420808855609220538085279477829472296762224572963791523526882776781390135944530950564292922752717677373456094349432482578484609923660156348549777177133236040345919887363215860733809409266723418615080228113893147881964566313336443360899657849248651927544624471429616412466387714882933474329953755281895446330491952523258721052147612186602969932897512)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126335341643391761948242884981605013728398639028036294310596610943257889941413050401798066]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 435 s19 13824 (Replay.Compact.unpack 435 13824 899385416197642165073116067569904448431657138363661992814197178383388589544174452235496948119949838741487915224745460970561260872810062843335404960321773653538103385048308076803461671626016433259398581658484660847078563250296075812099802805465793121021132175984091148446464132738855556334665947902169678773199659130021556048444448230849034918825262573621467240232384559409638798879081926522500881589498676542237944265368173455489186396252778854693633519951950204227115799415940822033259362796114181113128500463018942971317145313316573427870625436885112222537791988909471081295640520489362889013517772479816472374178186525527697575344004125451679501946810420492829057005360470528895883747799204347096759846189524442447426931889665171906805534231527041964788150309722076773363469868688934637854264997109163373791153803082629159237422172851643987557874215900230525046193313210855983906618157281379815038011668312768164655637088738942543846230454489485933806847835963210537072232930083930032299361395105884194316053788118268067425959783316062419386472655726914031212552213908530176491060397163458810650468336930580254938052144431268838677288156885128085297011331546711176437971699229791728546958398312669815526553769160757740976832685808421681071842457052936000149856963526952812626625156678391783175586762394180488431542686554354625298299356064727399221346848320335795093963117717381650360720531929949558759768641013701253337237009656473138207133832898412901079253915688649291652480819763005313108676759298733285807217204267703459674682260900706302457104043543789101002479863688501789784904278248825630654260002668586175999677110549012988734836228944593652109223787225176085660583768400976904556263899520745658035118842120037633595822934942519922018147170474792648964897409152109372739015721395418267282313373876130351264865529220332170625215299668359408358083903587143438385990122064098323192766955197131694016095110994524856438033996251213641853257186076587848728684300415635569834074283993498688902029148416250139618114159690100624392960293838943801474346548549232089182404998096902357562277200363535171427870651498384071716319029595751266794410711383067181630194497479101357331047467984783991378280218938851321977019890448959524747651235673711537162080136808195712604471731897045327898180209527663170653646231262792317867735622210632230794322912491396039455887996244253)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059061724203403057176012370540827216262771079786463789555758395008745480 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14258
  rw [show get s20 14258 = 32570059061724203403057176012370540827216262771079786463789555758395008745480 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059061724203403057176012370540827216262771079786463789555758395008745480)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059061724203403057176012370540827216262771079786463789555758395008745480 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059061724203403057176012370540827216262771079786463789555758395008745480 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b56,b61,b62,b63,b65,b76,b77,b86,b91,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
    exact eq.mpr (j10.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b56 b61 b62 b63 b65 b76 b77 b86 b91 b112 b113 b120 b125 b127
