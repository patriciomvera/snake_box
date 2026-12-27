import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 12644987756547) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4342023))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 44531361898505) (leaf 79715733987337)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 31339638366229) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 4325653) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 65426780774423) (leaf 48929945329673)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85216110813211) (.fork (leaf 698225385127853240133640929290) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 30239724199943)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4243755) (leaf 4358443)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 96210421899303)))) (.fork (.fork (leaf 34637770711055) (leaf 61026049777679)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 4325683))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (leaf 65425170161715)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633258007)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 100613300412471)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 66528439902263)))) (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 34638576115739) (.fork (leaf 32439015923739) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610801321311109234718) (leaf 4211007)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 51132995575877)))) (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868865245250) (.fork (leaf 44535523123271) (leaf 52232641437767)))) (.fork (.fork (leaf 4211015) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923))))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 51132727140421) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 4211023) (leaf 4391247)) (.fork (leaf 44535523156041) (.fork (leaf 44535523155985) (leaf 44535523123217)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 831958574674898568059919335440)) (.fork (leaf 4342097) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 48934106603603) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4325717)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 846815668756404478286534066198)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 119305132515401)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398278171) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 866625127531766708720460480542) (.fork (leaf 4211039) (leaf 4366867)))) (.fork (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (leaf 4391269))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225)))) (.fork (.fork (leaf 891386950115555052973120356392) (leaf 4309353)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 59930564993069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 61030076637231) (.fork (leaf 4334095) (leaf 67627952005219)))) (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 63228563054643) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 66528440377431) (leaf 66528440377399)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65428660084791) (leaf 70926621139049)))) (.fork (.fork (leaf 70926621139033) (leaf 70926621139001)) (.fork (leaf 70926621024345) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403))))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 74225961426947)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4505989) (.fork (leaf 4571525) (leaf 78624276406403)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 128106594902153))))) (.fork (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 4522389)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4571543) (leaf 87421711769627)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 87421577519247) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 124805778268291) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 101717107974323)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714710)) (.fork (leaf 106115691389111) (.fork (leaf 4407735) (leaf 106115288719541)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 136901614297257))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184553)) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 4473273) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 141304358510783)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4587975)))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128107668971721) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419248849) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 121510330671189)))) (.fork (.fork (leaf 123709890961621) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 1163737994057491022557568614550) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 4522455) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509657) (leaf 123709622493385)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 1168690358493065901385463300184) (.fork (leaf 4456921) (leaf 4473305)))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025162959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122610245099727)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 132507057856721)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005287166179)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 140204310192311)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956054201) (leaf 4497955)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 141304358756543) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140203773386943)))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 4522495) (leaf 141304358969537)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 98416021889041)) (.fork (leaf 137998441078801) (.fork (leaf 99517546799151) (leaf 138000454344751)))) (.fork (.fork (leaf 99517815234611) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 9663807499) (leaf 9664815120)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 12885426187)))) (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 10201751576)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 100065759117336)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 19 0 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 95668786282536)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2727947) (leaf 3088395)))) (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3678219)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22885302288) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 28925100048) (leaf 30133059600)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2793619)))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3678355) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 18321965080)))) (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 21543190552)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080061464) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 23019585560) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (leaf 26911899672)) (.fork (leaf 28522512408) (.fork (leaf 28925165592) (leaf 30133125144))))) (.fork (.fork (.fork (leaf 31072649240) (leaf 32280608792)) (.fork (leaf 33354350616) (.fork (leaf 34293874712) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),⟨(endpointC h 11 0 42 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 19 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3088419) (.fork (leaf 3121187) (leaf 3121315))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322096168)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))) (.fork (.fork (leaf 22885498920) (leaf 25301418024)) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 30133256232))))) (.fork (.fork (.fork (leaf 31072780328) (leaf 31609651240)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34294005800)))) (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 42 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 18322210870) (leaf 19932823606))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 26912145462) (leaf 28925411382)))) (.fork (.fork (leaf 30133370934) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 17516986432) (leaf 18322292800)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 25301614656) (.fork (leaf 26912227392) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2744387))))) (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3088451) (.fork (leaf 3121347) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3793091) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322358344) (leaf 18859229256))))) (.fork (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (leaf 22483107912) (leaf 25301680200)) (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 38 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 18322407502)))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20335673422) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 22885810254) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 30133567566) (leaf 32281051214)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 41 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 25301778516)))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 31073140820) (leaf 32281100372))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 34294366292)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 33354858582)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 38 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 62 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 12644987756547) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4342023))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 44531361898505) (leaf 79715733987337)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 31339638366229) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 4325653) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 65426780774423) (leaf 48929945329673)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85216110813211) (.fork (leaf 698225385127853240133640929290) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 30239724199943)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4243755) (leaf 4358443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 96210421899303)))) (.fork (.fork (leaf 34637770711055) (leaf 61026049777679)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 4325683))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (leaf 65425170161715)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 100613300412471)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 66528439902263)))) (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 34638576115739) (.fork (leaf 32439015923739) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356146207) (leaf 34638576148527)) (.fork (leaf 34638307647519) (.fork (leaf 787387293610801321311109234718) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 51132995575877)))) (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868865245250) (.fork (leaf 44535523123271) (leaf 52232641437767)))) (.fork (.fork (leaf 4211015) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923))))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 51132727140421) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 4211023) (leaf 4391247)) (.fork (leaf 44535523156041) (.fork (leaf 44535523155985) (leaf 44535523123217)))))) (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 831958574674898568059919335440)) (.fork (leaf 4342097) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 48934106603603) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4325717)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 846815668756404478286534066198))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 119305132515401)))))) (.fork (.fork (.fork (.fork (leaf 51133398278171) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 866625127531766708720460480542) (.fork (leaf 4211039) (leaf 4366867)))) (.fork (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (leaf 4391269))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225)))) (.fork (.fork (leaf 891386950115555052973120356392) (leaf 4309353)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 59930564993069)))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 61030076637231) (.fork (leaf 4334095) (leaf 67627952005219)))) (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 63228563054643) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 66528440377431) (leaf 66528440377399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65428660084791) (leaf 70926621139049)))) (.fork (.fork (leaf 70926621139033) (leaf 70926621139001)) (.fork (leaf 70926621024345) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403))))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 74225961426947))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4505989) (.fork (leaf 4571525) (leaf 78624276406403)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 128106594902153))))) (.fork (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 4522389)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4571543) (leaf 87421711769627)))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 87421577519247) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 124805778268291) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 101717107974323)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714710)) (.fork (leaf 106115691389111) (.fork (leaf 4407735) (leaf 106115288719541))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 136901614297257))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184553)) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 4473273) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 141304358510783)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4587975)))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128107668971721) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))) (.fork (.fork (.fork (.fork (leaf 141303419248849) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 121510330671189)))) (.fork (.fork (leaf 123709890961621) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 1163737994057491022557568614550) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 4522455) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509657) (leaf 123709622493385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 1168690358493065901385463300184) (.fork (leaf 4456921) (leaf 4473305)))) (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025162959)))))) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122610245099727)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 132507057856721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005287166179)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 141303956054201) (leaf 4497955)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))) (.fork (.fork (.fork (leaf 141304358756543) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140203773386943)))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 4522495) (leaf 141304358969537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) (.fork (.fork (.fork (leaf 96216998600721) (leaf 98416021889041)) (.fork (leaf 137998441078801) (.fork (leaf 99517546799151) (leaf 138000454344751)))) (.fork (.fork (leaf 99517815234611) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 12885426187)))) (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 10201751576)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 95668786282536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 116562057658446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2727947) (leaf 3088395)))) (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3678219)))))) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22885302288) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 28925100048) (leaf 30133059600)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2793619)))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3678355) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 18321965080)))) (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 21543190552)))))) (.fork (.fork (.fork (.fork (leaf 22080061464) (leaf 22348496920)) (.fork (leaf 22482714648) (.fork (leaf 23019585560) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (leaf 26911899672)) (.fork (leaf 28522512408) (.fork (leaf 28925165592) (leaf 30133125144))))) (.fork (.fork (.fork (leaf 31072649240) (leaf 32280608792)) (.fork (leaf 33354350616) (.fork (leaf 34293874712) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3088419) (.fork (leaf 3121187) (leaf 3121315))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322096168)))))) (.fork (.fork (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))) (.fork (.fork (leaf 22885498920) (leaf 25301418024)) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 30133256232))))) (.fork (.fork (.fork (leaf 31072780328) (leaf 31609651240)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34294005800)))) (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 18322210870) (leaf 19932823606))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 26912145462) (leaf 28925411382)))) (.fork (.fork (leaf 30133370934) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 17516986432) (leaf 18322292800)))))) (.fork (.fork (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640)))) (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 25301614656) (.fork (leaf 26912227392) (leaf 28522840128))))) (.fork (.fork (.fork (leaf 28925493312) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2744387))))) (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3088451) (.fork (leaf 3121347) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947)))))) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3793091) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322358344) (leaf 18859229256))))) (.fork (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (leaf 22483107912) (leaf 25301680200)) (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 18322407502)))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20335673422) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 22885810254) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 30133567566) (leaf 32281051214)))))) (.fork (.fork (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 25301778516)))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 31073140820) (leaf 32281100372))))) (.fork (.fork (.fork (leaf 33354842196) (leaf 34294366292)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 33354858582))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,249914984625692740376979467474434691075,2436488464164506157716462047239,51226667683527035787127727552567196618490045762273916980826155,26611551472501694385986224773140553,170161711646017024453073155569078505546,20690494333762205640413192758431836,297767842154853557047076814216054706279,20771574467875787060727238515757205,186104251986542214890497141950568992918,186104251986539797038821883895200616599,43974660955555465882030788471492760,204715715923834479875035254791665914011,180786690887054981592196098807461843100,22717804197570936019325552790081695,2795589178279578608743152335584827031729545696354209435811,252573765135816230549585931142220648612,42512821916204311943080085215842469,38944762048520955777485351886524590,180786690887057399296261342489443832011,225985959915699185630443369616426799334,252573765106100831984798803976665862405,180786690887057399296261375476134842631,32886730854116157514563312765433374896712696566027,4496476306026850073976747790604,225985959915699185630443349819848954125,2177945403340812686520137377560824216293646,227315350190570389196951915106518372623,180786690887054981592196065821307703570,200728924847805014869292762748299022621,22068687851214777970012097658523961,28162374138756188924871727757133550941194636922658919819839175250540499333,36348613619248819020206102291976585,204715716399240931661029344854877540747,13738239170499473369203402596375472641592136076,43567269502090665129625028923593102,1481004571746774251303190768474697601946000,196739373710084838569004015051107209618,4753999269073820604872522731923,22717804196366732980586532435136917,3169205089899514502266808701334,281811994949073091083036218040371122583,34400878286054996355003299541553562,139864740251,140940972444,145237709213,110339658143,297766625527204496884829708158133866913,281815159004971260743622292214492959139,252573765135816230549585931148931764644,319035490701483669729178003869753414053,2951377208353343733151826252200,149531234729,139865002410,149533528491,212692057483959033993285391561339703724,133428187566,3347527697054309484932488565167,281811264772426257750606996552715342257,142013272498,285803329829589708031888176537700602292,15578396065443909484708332898619830,42918648374063510722972253082227128,101030090274871637800221066389944144313,3288099320137791868688260272570,3288099321908733349556975440315,1484759985806680735895459857299617038740705919328588221,3723878398533872701730916635072,3268289863133344097525284803009,1393966071032206892330924618769496099525059,1039010704079137386782782687777683194542043794001088963286003569847079116281619106581488865754,2341300881777161219535163002824500014649819,126832057677170867311379500244851092518987358845456135201952221560614000681731988058804700,126832482754591089643074584782980894553677245472825999836001450582591489704739936542921184,230706168944690699672328499461680245723650544857540031596731497784684965040611,736386377231195370758017632740355496327916691662049773,212692057929625910616795628322530791919,212692057483891333409445156183183167984,2206991148294064896001969964121238533673771585601999573489,35537218114064400260445069748408818,11927324643837027873839625765130742,11927324643837027873837426741875191,9220256519087404756477116967613463255043520237157201187327]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4422198363409826918539651438088090623631228576237558010730552021970898307548480880746574028536749622960153178756882150377850231349960810583249462082147316457558820010840698795013665355231502301641318251891655248099343898445670003774764521284186167413476018457985182405961946533020628947018424344059456031519400299104358117838797972560262253736522674740797512537651278292896072254193750259747950427498507444963577661792457189592569994630234632863693656972051733403465000786253642406600732972522681381993523863381797376230753877161954471593244759244232037198317866119380551454218781373932857284711700229921201458478541616656035249992005596736330155954048006278147920984119113975694714103223225138381777084691618906806299928443323680511865746067943777491066955714058869056183279013501202179341116749897459297799334690257354204890293119673623009507342445644457763596846172936274610848643618061051234831439790924287346112907146298120580475763442067241115269521237934237052966666930981122441036273865912658747502646477131001121881860171608207941582131785346206192597677664840045669654353891083106821126673329825324324033625757623634069241823555453079565126925907433341920202234453623213996062794653967046825976594472247907745020615121187160829770779488747763088737337283550673929637270396710191441112054466204165111393002928131840519112168726481708630322717705429565245924083208867556557414525494860744591116432151858410685972937207227895751280026978776674116708983609510108769630770153844214823090955728885445404492006851456891604849178870107932942531562675940555678113735790034371229823959805624216195840912252443734610799176237150412252367427683897513608460859242719260298369239977065234644948511407965757284369970642991756873375429928342625014754903242055881767459390537331292761263272146404533698738032362286123703407051037988846739721494058231554545233104684091897547859010551924329166757477050088849602438714097424270318895206308190127657997665650860896240264562317090481669801640277841774096606387677612235857370728254251177215246039279064239937996000155018508686147869290562489675693547724080718184809640856009449139812665558375614667614735476916676231059278326933042493373027505879590109310872564133097909394274204588310848201148157794533554312141335530172478014450170821683320591601577673553226179891933941041825965141058035090399240339265699836696310659388946125200943319820288724883536921565677527753420712692625585322598143911036021505167992057345287730326041776746206359433879518520634453396885942295612745966035032310721375219283054395202174675684592845793159225612429622264974934636706674632427353540773309790045941630949986513119399089189335447750068175310480061561655639995975147540503673768398464850998447779474559209658075379094542509598978277214570678519286268838414554754206887765845795085852217373033551940345857955296817537509436892403153334810320913810388497141821797916402885633201094434470470853424606495017681132199351838108075309534707598024837770900932361182122201581475333776967935914141236650643294694763324684441061513699998986815311772616572872168584726122867990736742518464739444901064530831588219349883144895854188306604098582)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [736386376695977485993282677343498257784356015518519880,212692057483959033993285395959386706542,168166896007538530054252413313636373117,28162468524904025283477388002745031846700807697881440487747590280803521198,220668398984603230484223859161219601072,28162374138752171260960100683034060914476935125589516626619712367873528500,170160738040838446568459869802175402771,3169281252668872081673844429593,25962752021863400093065536457970461,25962752094399687139706235322405662,265862476112590165051119559366939251579,51428270719529638151041183442543408423900579098122907793789865,37635699906014291104686,1644360053834124851057981014944967000495066,28162508964824026426275867118789431849617209538482172242903353170158687211,757356370195472797045317198388194342794760157261501430,35537218124943994551041024373494777,196739374185455023761037313553412002811,24016036828635119678110564402598909,25962128094038233239534298612110335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 867525717346071047483208109472470420371460080986429932854200129126203117612331379934568956062157522354538920343800026879730531229012850065882301621065717481468033158843347499666947034088293289467311950750761145218576433443849837994056998147362884921965076995217023646983578642843286395637311086569377586484732733494442393937870066949352475980603956301050000611892934069907153933439997910105878750707714977246011371036234615756244903806398059746788263658463228552273147680992474207270526339473681519831661554219258916394549464915547829476460227119770822225568262719772564735687261082559246386080796017313812032431155900362248307685150124013737070816187833387028143231607495737727510111123698605551635244687600472963160684231954237150181181873269545929135682156680736719430980245657311177362100840671325507861303534034345277898290117943905749063796417488420712216485418469961392120926745102079535644458376720908292315340774737885075710249688905172096665674647318266686936184395310371101342954295996410029863209411972741235457465610778868428547857832591225838162123838266345626356587643775894867355444418058379245530521727542347169624141559603194731248455329215645545037424038013901044571132271826442004593129615834135081150966052161559565940752505011665726609763985745958636293138100663109992523473416657374700872365676071765795670512855472229793336295593822554300189386089603315090955447348161605490917205390783577882694650423260304266240721784120105001770417235676833711307619759889833112071896813865519936083114033155138606376210771315433877630188080873729111347892147720973920526532908357820203420408860881874826046964168399748636861449542649856230112466365778334675909297664773826212001191255173586945134710592675075065246922550601090546717809244855035788692111602014062743085974549880607001245263175626202434034475647762292170923892976691451276019763509296731845823976555321509650816934746505160741594146792647498833135675896353069355446958290379024637146802228587336876836615510917622245337098919814481485431158544403731499791372838890062216749448890179938019294029156111401331378960072677089865797258960885947947577373724714952659304829262673799505468563031725112267599517301125610858850830519508280084664416998952959546254322858498032416392481128584441601755899618235129456082334692356851737547599255596949249574860736989357107158959393093785216276523888871915529302725604786396233252715987761671965378296805669235786651702969017762107260131254820076357017045550451066688755762233547375029844466074875646746996201681046196537808263343126613818007886782651384519283055920329369547603296489798324206702145973517456014700202905887693669818737213566126190368693952245230885200176896762887202230173086351316443693019095647469340992763322580667495675858949930313860551131073914550528133401240178247572699513669875782009869161190363252147146922008513032212332131486883748128721111668265578153047220754340327353570066712495568)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962722379003041012121121044599835,3169205088866370713557492831261,2177964678688214697677821434983189379027998,34401264525765547754731697400452138,265862476172014914599720371987679810627,2341300876828104719811334990829858818790468,43162096766047774152942870219265093,186104251986539797038821883895201076302,2177966007916359039027399922791764577490166,2341300877964058310528334680080217579885815,43242750948432238402841872903017722,180786690857339584946068513693184038139,66265298808847388579069,297767842768886324823232586211785708798,30830530399284353119650688324736255,285804709538530755002259443106014762240,4199373111202938668743448073473,200934070012590888359717714415147744004763365709362035368130931356060351352815513953244418,203918009431049608212730897617057464897973032804959796385170247141236700073029415652562180,191982251757214728800678182907759172062510493041587903984229754867215051897774280870466821,265862476172014914599720371986606068998,297767842154862020708585894520412968201,38944762048520955705410162441327883,32454242362093741088905258800256271,2911758290802637286683556648208,2341300877963929563555027474510490168104209,148459853078,36348465030176330186136438178845976,297767761025218770251015761027040023835,69726994908578258965887068188239551955203603657810862286455884821419789275559318260326426092564911389,149533594910,36348603640774365979220955191317792,34887794776707811614253449079100706,25962752089563983807211123655054628,1312278361954264455983296472381983234987305,93546855044296985752375589306506166842485406995757,4536095224758220198756466627886,22068687848796335998934887491474736,41657524977320113908159717963498964063937754142004,827662427258572401453511522205702636180790,42594189297145527381072347183256888,34401314102605517420796239815284027,24015016763624158979734246875469118,38944762012252738377101318684677442,329669314529129430118844100839923422532,1484751216796856746488319447382238405419644354066552138,14808849185206517934039650876789580466521249100,277024525183288244609248547340865535719688494827934363666549094915945325886917488086619469,329669314529127012267078770800868201806,44542568424457712653901311507502416,19310735824332138836455026089268562,319034273459795795980652983019463775572,111667484381026326074902016743526929753,329669314529127007691781828566540883290,212692057454248473050364196373801211228,127620898083944847390648480722466903392,41945152189828673927506035142104417,160190229542621812932054165234733815140,308311653630080067805386089,220668399459952862018772237913366631787,38133366589275718217158620500137325,220668399459952862018772237907192354159,24649501524097956743606453636510119808939155184265522101501762501224965255421825652080,2733473160643470340087429076337,30830976061325863755319075577107828,26616167211677565670782511354718554829355891454440374968432260023916959120,1137509385371621685994188157317080332076561649256306066,111667484549423647675255799283955832215,40242826342711010456606833787803033,111667484549423649446197269157554427292,200727545010060170946699873308924908957,5689198197835837794447486268517382009913249001548968039851,200727545010068633427437175704557557165,273045939292009951472005489355690968998884845621555581927025383100800049910817221082355119,170155869668251019964563625116552664497,30830530399284353119650679734310323,38944762048520955687408959950427575,319032975336057515630781027820275504568,319034273459798214422588022636518839738,2911758290802529200292499756478,187428449716935442372303115347059611072,12163225639456806513634387117324922621347724758801905522139,70820753810908187958531963755373732764932554161662067507607279267934062243944365444989596557160027633,1075206532583095375645870998752948293571557676246462628153468525676242481269793869672616371840479646193151]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 179249423138080408337924878567869019879544975679672889542897850458227603607867196536306613985743846820266505320142521447442022284410501514277001095272548079027496028836961465085523636607532323894547151742508202258977088533771924139777800889778907842043855546208033322942231806176207421069457764909897902971489332415421902300011723832958752379632211321607317012536073562151822947758643414729639477209165100070657583917509248957807573436432501301917346597421620593675354336236313685197432968332166993665465181916895119270608836909032995365021294062964545299409053798923332527282287860604656006153398367617445454076260409199674611960805570285638784472732208757056538043020553856187607797333010197665773935855508543304584780681881274526966581876679460097958512001831742506113852738079212081142226505266707028719459635185819210450260744093891939054227283404510421713803742984453880736726900851772791528171817474615967473681829169337170833410004907316889543735588903559404647388021589404221742312236277769662210472017950056779099536766629266282563321222830410945841003774950341944120870595464261127445753029430668059830236397332195384386022277667335315285713568864138008848500099026765808966415227844605992029475358650443488657477582528773661493838017958353485829654325890569559017858708224841774886111631891889513859014588173230768900687685303046676423662607618889014103679664062798627142993632637296693979663018479613523060579137549202099382162837081675348935995242450958586099153438502316217483894579633358981412420839860199527464336216589262477831797955652728906711410367581799611006023269601091678876447012449171278833432279458688165377236078531551928356951971156160348088981053553786164094485683098061522538598674463250819264084793063645541161071811905664821952946240656501126905783476645617435417335508259272546155050508744388035441309144563941990898915235563229650161363929559090930548359196497360828925353114526536954799344125066898375712538312552624576668897673110843342470830966090218475435933775304254942817794984145727489258715376378641196148845694833006183456127518627669365539673877830643790472182948155176476417786407703438867499083936801936276457663068822151179946291944292800650662440692443232714583675613770070623281833658355042791056350057952955716972302322063716353633683309395977435328429490893575983622183927113497380316870279630461603189318540540038020536186730352973125332968430075927034604797818646565316142613344883025160891861580408278342783407193358052622081658568957022364585471700653904751974283000646000406431834564978127841417441797424540341562940967751958587125943834964369613134605673138086718757608056073223434510172163853687456834257128152051538821584097181383902679036167657249399970081446012577599514831148637173437957420951939203283157901840547039776851662045599348147456978354826731330233539726686645709055671705338345667319456574852470825977639840309430631556788720472782847257063939721310625799838446028462381051608248000221508702278682247359084485684110448355149122380868550005621348600588555488947497197798973686939757022983001780832435950135257303332009031769827681186559877159692946398084958958503171943833623738822951216)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26611551472501694331934218119288343,3941850149484205748954369037848,721437409517946526535355835462225065710139782403462712,6277775276463781696992089411823892631357153653902707267137,24502874109260193320881697697502791,766340951912416036634858279345027335400207172883748425,231610794803681094160853157800014382094007985624322565865769696510707335894668,38944762012252738341072510657762958,952905618907029292435490987557516206675604,148460836501,24502874146735860711267074377717398,308309292158608258978551447,51427927392634344607487485861391073991860869637729904981579447,571203542291093471289572832685558584907531687612669600086082358452758508909849579730614694853365254330079,766340949771370262368851529463164232914177246240708320,5811917573165334802979642405809210453676759273488624916217,1644360053834124834132871930343378427254523,220668398984582678007402633110841857790,220668398984575424452448907742681634592,297767842768886324675532517439380133669,200734117808355358642840545602935658282,3723869935167475475813290907437,1393966069733855292082216440842917719578527,30506011845625926320801133582653347,24015571422417713554258430401976231,329669314667782341886543331485206189993,267575383691502298408619825379850532430831420107020304217549636183561115690633687720794026,26936099741556029352577140663916461,28272990826266008669238637833274923621153767957977044195611983175939266537,1481004570367263352856031381048371540400106,1055311468406143592420651307500685979289424434046606589847944952933699965223401914811942508534,171476334573531860769539999293702772728,24503042583951422942627205405415417,265862475865002157194043504385235359739,249914984625692740376979467476850612220,539777323457579985347403421257075583483824074696628912548059650047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 96878307793327412999932441650851786673620340561877940250117666365486413442172701137223366526968399050534152359277590372195206971140047614529211555829036215135740486767794309405723109425944700876635372449476977489746746285614813490070222084232048033896000998553089511489790892999249466140370391129506006735796477036941483214050287192449026269407998753391344026251498165084520736736631747398818264886759746521897585538184834360106890564591534331819650646581895181821209419756847936232958771754914232812540091369817490059847103819446064664134580550113240745213868734636224739766666150665894942800652989250139165693524734633578478322615509652023892962841474682659744409629586344707326762966692050461505175761836760783036325465687307667514504894460085892240205916485740778525367597063818587600152249712182837164319218357743965324507024038973803413981729376321813032292773613312479495538301522638788319529696040924711318212828257648402006978488748956732951735154520376469183297500827858503638211507360315961313105274878887300943718064417796000674126585518170824119482210592834330235650375674057007024036788799989777521428906263710486460938238164830765761499561317372741337009733313003067731101251315805410597992553777976222656310615345117346434192961324259562835856523460604343328049851519165121618930837823992883396548735557286129906383180841443383621501722330625236761706849505554022794763446983959421462896611742303242403204259307923209029007828416284691440654046980575519879696900088720127950447262330114661648172729590137522170956019150252489485540772925989182121390362462404414432724891738445415095950254145039269757908433779677042373536903695992706021383107339595628762302794040617638359252095629171399399921714050403546182080655795272573576314016188183741784400123344657824958132225296487636388265878701878917706250693143181011489317421579484870666116712635886184194676730647796409655631716754670780107725124525981210875733501908362511155894713429736873696542753555843903466085365260523337216386168047197172124839192559864215203365284881887364912301407903162675375091266414627504120353119911983298762767669524005622410971332882096728344478817625739552844752960939182008392163126741337254515352245492045594603767802458936839569293810042585806800117527882151466126490577163639638607095311798620285675405767654909261190936177414363000181718779811141239160910900203093411175533363713748432569157589926688649590681651853334190756633735935655707790840744629928825636778710434255047858566118331817442279179650240093952136401876641698601822346915735611121416383405285239633759469506575511650706739449626094435570102212994942824145006783607961436299356062654029428988128445615921761085393852753374868017902274915828319232884155610193019395939412832829228230353216845163169198027975263320770697570239454329638140214356983687529617799512380116563914844195333305617024484894935478429997009851193984454107054250273992348637448680489770716755541046371394042195615416372)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [38944454997077333451023074685098004,180786690877146625427060612515202603029,25962752089563983933327306921515031,571203542291073091480667936752294169493602857899479173716126041186401030717593653384637908323745090967580,180786690887057403723516010550748518446,30506011845625926320801136804272343,271056646346370804903707501116878278311534613162601738239632884021813232169721421349525732,8511596058176178471333381328822165514098563828789143497457107379375199110337564604319237348104575,127618220568187832089070286688479877505,69726994908579254037163059845711179914533703940516589272399709923987279713433539455680917095678318984,4199373112531194322840518400395,42837340469862738669863241236421008,5268800961895575607762986801553,43486615319706200879726026239842707,272548616055600164830173647861318740831835981614993781391954275952492710660759021476125079,274537909001239311398795176853906024192237806218183172261716131860065348648809154978257304,45110475893359959425771834543511962,45434994447018386152554990564088219,138791066012,138791328157,138792376734,138790803872,138791590305,138791852450,138791983523,138792114596,138792245669,138792638886,41944676733798531495709248820713895,139867363752,139865528746,139865790891,139866053036,42269195287456958222492404841290157,5159862238438462143571863869870,145238497711,145237449136,145239022001,145240332722,145236662707,145237973428,145238628789,145238759862,269067353400731658334762431370516402278081196415176800187501671285654773934716954078091703,269067353400731658335085972124290994951132788559412347369871028114240594181671287847393720,146310076857,146312960442,44218049870799285927118155486927291,140937828798,140938353087,140939401664,140939794881,42593713841115384949275560861866434,142011308484,142012094917,142013143494,142014192071,42918232394773811676058716882442696,143085312457,143087147466,143086885323,143085050316,143086754255,143087016400,143087278545,144159054290,144159971795,144158792148,144159578581,144160365014,147384998359,147386046936,147386571225,147385915866,147385522651,147387095516,148457953757,148461099486,148458740191,148459985376,148457560545,148457888226,275035232237649098040627018348278252359286670224744972796787239008372687898867354584488419,149531695588,149534317029,150607010278,150605437415,150606223848,150606420457,150605044202,150605371883,150605634028,279013818128927391177870076333452819080090319431123754536310950823517963874967621588752877,279013818128927391178193617087227411753141911575359301718680307652103784121921955358054894,42269848960903835281478738002483695,42594367514562262008261894023059952,42918886068220688735045050043636209,43243404621879115461828206064212466,127616597381139409817474135336864094707,41945350216704183943947613135673844,42594387324021037397513925176826357,43243424431337890851080237217978870,42837994143311386508185462827784695,42838013952770161861408697499458040,43162037289307330768059620097661433,42513000181990477314493308056508922,8762595218031459531729805416700411,8762595218031459531729811590748668,42269611266746657269405941041076733,43163225779453746131677400647473662,43487744333112172858460556668049919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 77448130016294748537818578499117805474930587501846353102817381665810152349528988279802847248953748189065645704772334370963818432836045136645912976565834387322397065359385383030459871762658760998425150862751662936952506321461553835284733393573094477279015962436608904602974780780943552800587619471625067201389256923345546071061746298580435499602034363903152227388135456318345680314919236846779772956833328611613580740424179922643107485735570581323308066691246997985785447176829797662849530472899433213365730825450594104997034414621549504770116330662564920307994323275504070192307945292549204378221250971418262407533479667227654004571386535087231872523736028818556961845627687321371950587011885286505782860263506293459673728341688776750796189929835407071937074608391784222402430526905059385748502720735344514496417448970776455008642559013041474818273704473020860326933738416268986104316878816405934835209059422702875923103520622043341480697542055947903070896094328287153233376589342147188720138849677039466848867727416468912872261003606818416035009569490380564336159772105360978210204120231586371424475597751656091801775855607600180647198356744560887886957306627118199450979198709371987809959184225970762619363342723694008181921485944347121609328357050595404715947689902015905900245330969492938348609165259025676331489551340691010909352059431161038524851270341159850728023866941366236901236719692261549490363079141831675366907122567915928568982290505595984456047998988081133934799343352264741554992082938114731859371689733880140063348808647505047358979888541915448592130751148890542601078373127848775726696449144081296613282929207676235910648425760924884011061123539119539125353303189904916783631966995840079199814102269920825973702675501560064934067821069210888073692626521237890354744387254085106702228338086141113470263523958533259335206587273415746077813299411122811128588232858654681510423085545504480605135467809705582829689136339887059461558228581109280775935917353579088976612456023040007552967508069462730469267852448942144827318114397364207675746836340323986897796743589898630197201717205370627939158707199255113769415453907406256737544112451172804196306434397798194297045890661729969924488051439847264049786107261796200156036567654744859322415888487978516467886609169107109343477311035167663205010498151743519943162389628244882865483529086238583768649561683084487887170495956025974137679238470173206069694600227510898964394266388778111189749709825531772116744382456827282888974417353292012093825410650155488953354348826633798556619666058561921092627517499033151122001386681083839723874631595553921097986650417171000876102573118687191642408400202846001534319152269495219359907669431468066389193735627132541472433333276018884109824055368695619530223539453670085190163951955725539469822340159613544743163020033042614606160248918445468470080767490846900641108202110429360827613668964941268539923120823936058711032394597633379103211464531454615829416943404470466987073898445011525010634167891481049813555080683409836898502361131510242755730852209832703745235864077069724346410465657860487215611185648801141969911231331778354619600348593401642803973797059547029963932584504921262820002968008518905654844228694361511128312781580992810787312336271198918835658976751489486789669354838816089261539817163633)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [44217594224227918884573400583510528,44866631331544772338139712624663041,45515668438861625791706024665815554,34401264526974030852492955592595971,25963197756440607443559670334102020,24528084718333848676723353810442839844331465540693607833023795331550335858497987549701,26936753373896771997326899487873542,2931508511770125558515583162887,2931520601028285667213412932104,37159692081219339868212979138927113,26936753373896771997326893313595914,32291636424574613711617968346077707,3169281252668872081673844431372,4437086614293784211702045219341,4437010451524426632295009491470,4437086614293820249297304689167,30830500683885788332523516058835472,3723878398533908730527935633937,3723878398533872701730916669970,3723878398533908756916214700563,3723869935610413541557664487956,3763492480381300689683561191957,3466384448821147227393929189910,4753961791930654664802058639895,4753999269073784576075503770136,4516285764802221305012859181593,4516285765982939033117443496474,4516285765982939033116906625563,3941811461496542637806823086620,3941850147122770305940413684253,3307908780684068547398021356062,3307889435804919377075756276255,4674761433972263605541853207072,216680227991626147812073673799340497441,4357848779192263241168394656290,3723878398533908756920509667875,2931567749578026538715247286820,2931509719957967308410813946405,3248480404358026903089242708518,3248480404358026903088705837607,3149471794041146863020470639144,3347527697054273456135469603369,3327718239459457803827758504490,5051104882929962842485103204907,4516285765982812925730270485036,4516285765982939033117445462573,4575694797429831507103957064238,4575714142308998702820923480623,4516266421989107470946063882800,215350837716757361801984392577199217201,3565402728330794740662689602098,3288099321908733349558586055219,3288099321908679299764377229876,4753999269073820613670763239990,4575714142308998702820921645623,4575714142308998702819847903800,4753999269073820613668615756345,4199373110022220940639400630842,4199373111202938668743985863227,280485769175771770241790212776003836476,3882421773158037992859834128957,4714380351523042100809141459518,4833217761362263787724288039487,4437086614293820240499064183360,4437086614293820249297305213505,4437086614293820249295157205570,3169281252668908119269104425539,3307908780684086572791647115844,3307908780684086572792722692677,2931567749577900431328611146310,2931567749578026538715785075271,2931567749578026538715784157768,2931567748397308810611199842889,3248480404358026903089244674634,3248461060364195340917863094859,3248480403177309174984658393676,3248480404357900795702069697101,4476666848432160529054062221902,34400878289681773813847194585012815,24014927634359034497631122274654800,36348613544294680262278551577205329,36348603640773628055414814773615187,4437085405367964597072870513236,25962722379003041012127721604520533,4199373111055364716153771661910,24015403004544226530929624579447383,38944613459447729001544553591249496,26936277996459205673996728802875993,38944613459448024221507326982003290,26936278003712760627722096963099227,38944762048520955777487549300513372,36348613619248818930118715507743325,69726994908578258237386222748082784362012067614682516322590875285722757299507727610939324937701628511,265862475865004575045682733644121643617,4549711394572603867728902718383357571207633507,34888101768912445249870628528560740,26611551472501989533895802172480101,26611551472501989515868194491079270,26936753373896771997313703469292145,354244615838900883189965544579389299315,12163153856342387330883731875086823016473211623996599573108,2896563935180329289225474785376220488997493,265862476172014914599450145013847562870,30506011845625926320801142173080183,10544766670267242386942714080437423178983288814222006819452,18323802805699752119987750891439734114323891413437379081514705273157459687636421290662157309975165,36347989610424589072672802137447038,26936753373896771997313699174062720,1644360053833649465157786344317817163553409,2204199759058793745079147116475653273795448207553116833212421644156513731589832238905240328835,2232718262727476550288782617669358555330065239884873578991081334587307453430855392297330154118,37484418632984506334753979539856007,33270094733349629495796753695700226338307828032601428302614206345839807427071246867081,4516285767311230720409044392587,37484250257423127868046414793087628,265863855375867962913309200399693519501,372203474579307724337596985681841822351,329669314667782341886561352488838503074,38944762012251852933385782236813989,36348613544293942248382821322201861,38944762012252295673273344550509319,26611719851690145441419647567272716,30506011840787713996916018015607592,1341079759840499971006083916684386130050996685400185686,2874788520043643710325391624171279861750697,8511596058176178471357807658276306838907899183692438316656106130245114661664839561210984837258228,8511596058176178471357807658276306838908242471673058335521445929422635943130813031540403508190197,1017796326450756385323303527610906519970856638473640952,157122042436485520159703673733862617460938336803834,6039449353835477718754596955561770408824338184653359693939816679611391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5126248779843913648488327888964959673545619871117729883547376035323335831363931182776178557264542004260061998361253201071988201021224669763640392582787842855081215970376455066980397721631983829756206940716334988595369824629326623018202260616178633591297602491035232757245186019771197846396457174459331881013612026179773929618834965970452360515156626527157996851738411190694806178374129221056590691878989894420021040275451271162094497189899795209602499711268819190415982948980231488840959906574515400000120394310739633512140296978613301326264696490944030094546672436619275106364369767332364945100721766068602284387325993793694206424793452379566611801044713493460860313890637925645334786454627477129912643666104729562310156171087808435679925254594296565744290680754088413073490399378178557400319028994269049959258497968116464171288911128288808337723765052461909219143405433762824795319364426423783210663459895426496589879215020889123243138191624750987058891532542746814543650342256914582237780670828898134955887279772944672456014210690059145956965840921860521375843813812964439313139672626590412506406512525691825187105008658812826199650977337428030380494740614286495976637330158200118538743793256235191877719201890308514519349807208092071396988854188478608642550069572786229742632319604113157666835621433737391541713552759194436405580261563064196391443893669631358381514839595978553720873117337576780392876958449831850883329606708228406575405726855448112591041646295391461025512217441210013499915669274321038224513269592279072826527453566323004876550590130163792551941078473435187677399467860381973230616328848905005667259002326495170085374067583834438552053563140488207057602798089657369785168195951110592364699390791322870487125174313015285482853821522675659975685591242261070289985285135196262821859177130936200613712320551439546821242784357275284656552502413359688936331217329447228599059672605023676094485724761960040340224091400158995703279673505690451187392863076536906857406423204209768161975184765175478242591449076964986504039903149350127446922469597617001262047878749344877249606173087981967168705137998523135819090546643904538117497579220698348756808943753510151399958686855697284713969000046453633472270746001676846632248505795922291722062063776796039409567434396409698879998317598764434455999715655524485581834669773549299371273489236848785578945904976461794344807522597171387679431519761973410129974621475962153268660787910791041345019926258840795156448631385082807598489651955550847819971654249810946027345371844118366673031675332896129620196298948440951049198176239158583098020219694447152019303785899113502276848741832332847837044699173061329676715851103454174511847883436922629083834213024750065264631013027636935170972556582772782293390204277453147153461821912772525261309030528164134919479054684885897438821182545616845939883416978908107949653494570723998274688101882749364789347910067239021073696724103122832846223630066626511353837950813061449421323044904013410916457456638005561258771705472315651388000475637512422489803263924973618513949023558757575743146695589046933300279747226461896213850582025255076258829365717535812080962859210714921663411801036627196179816702724672635083614350897899780704265363352361830880261201247147286892808275800213870087566657716626689670599095815897031455956861611020657387585111256763080148494399253389243484290023706)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [25962752094407951443202838046874728,2700651025758472939899007879572004011416681,2700651025758472939898860197533023278111850,2236792334680145522459442247490201918252428151054367563661462964850664592251475795798295321748,38944762048520955687397962955103388,36348613544293942338457013966609566,36348613619248818930129712503495870,2285681198112173188529884944012026994117663392502350033676730335635169743445795876746696858817,285799435537612702230394078295844396226,904041075565377921909525143115272847847696676619230552,8511596058176178471361426161064972970014885767993762913944797741422294167831098687625842143632866,25962752094399687139712835882327523,2341280274929994897358997897899396608466404,41378641290188386404907991969537510,30830530399283615249887734573473255,69726994908579254037355768642457628753141157392364548755266530137604928327842405412011657195519221226,69726994908580746007027933677436350696720176710530957041758100397065247669659372525709801617842249195,41378651200962255605644569186606574,26611551471292768566375994720820719,26611383109028836191610010159291889,2285681198112173188529111665335164427662468031673496716389704336220339280013072302992329285107,2945653665003042088581688901435088437091828,36348613619248819020190709665766901,26286993318060046824709804441837046,265862475865002155865607695309296115191,24015403003335005581424214561463801,8141586134879372922817173994998779313848241154857617169918,24015403003335005581428613681815039]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10907248334944253050185074441908225433839761547279441824272936916386138636059046677911499657472585140249959276613212899340699766293322410620675474873336555954188348631521042568001268464615224142543879609325422049375462415642957170610913844525141588802385282878617773353726027452140730560076481214338117071595799570428807523416726718280890995541415523693209485944982257981010666519610016519853665149608746637394150946383524139202358328927387342707455274284841117787914152780763705915816896809693826531770529371520631226311214102559350664181068539497806353334632176079928593285558725901385728753567500335827293050339792959521025252273051720533353249116272600360591289849943924619914590814101665802105447192635473727964398327255261335304931672319275632733278605479803179162864267794228521245160440485538024763598632477857159661033620855553450169953241520164757617828674233166399586988070264489788003344644308546641728828036758112770208815432259744138334678805232808640482411391203636053300683868364462584584247118872416416965357663064784259460909597047100808979061643446101859607884995228063211818782896359279107054596644087254734933728014228186238984713744164384398178292555344782785664397985689481509811881223550027640984529802582991575197220671265353007940258653407514147674895827582363104650497662970709831243367256529306302672491058770596169542265807482223452817133820216686205103829927733381304842773149827712579652082616400915561048246311265689366397503086544510459305804963629886969207835451178714241551871022589585316352171459432324907444608892124227716217083068813414825856273640497744557332724966192790289311141580941975354807289622358283126326638660339039078856166294728051035381379979481314957711366725162306044097814963228734561793527483837288476744195050312589396426057440216184847394786565697339504825072971392718743174227365111598899780404188142808605276378161351210434780482334683559412545199682646437344739664821624158034705391011883508742761217415466957789055884000858326941448980676550764855841967550108831651244408359762938056191713819101014620540440813337346232244072345585501083110048145350901456153890837944500938520021768218748235371413051267526755639334154805753231399440831282443309692712256042626603627393630664791195456113789336421624482790872762251202137446622838327842101248885020751292623979245863783082902736673112582628245688301312749537993712250931842624750220011884761803184220167124917368950300138351124518623553558649032854667472965279741763688493926901540293952158195956070918867624349165981690638684040367871897714792152293743582449341936997541212724304109349001615954551486773110997785685255509596154670900516639968872321137908722375948745807485076342242706252621817544095825352786317395702324257629320035528837904948033297992953808641593341376469333424895506556274902186258187441838386351584169303569306236583860597460610714865442956916956825407208295828)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4516285765982921018718397144577,34238985495089327422093531833015810,2253088622490821411148816534320614377085644537374841736379526089030669179216858915693394927108,27748455804794756830026510030839308,751327671079381300143742187551609514912241527158021645,34401264547527393225536329593560590,36348613619248819020188510105640465,168821191800840131848027118312841203506587338120726,38944762048520955777469957113126426,82526759442496078367100765958230156008233086581051179044942099045537234613047904478658055347619294813886293745179,24015571422418008684149211246239260,18323802805699752119993178645622733310984371303359661550208223806865628019848367585115051589115421,36997412993724048735567014504177184,2901980534962489597410538748409165874568737,1677031148742631301095789977472634523885091,2931567749430542671314674818596,2931530272730134617810258927143,2931567750906282192812317613609,265862475864986437616253205729169940011,3248480404210543035688134417964,180786690857339584945564070951157767725,22068687851214777970012093631700526,1039013190695334286051438150490987001232734842381487243356553885618571923407106461041921465903,348928272010818129802198241841128775217,329669314667782341886561350289278377522,1595459959802725429652189596414422045134519129371418168,3248480404358008888690196356666,1030085803425866628615685381696,269076216857204261092638056723393087728635500026385448468948642857109268810357889494425153,138253991962742876746046859520825105987,4679299418448470814298495898418125830108620878100658185975795483529661557293810210229546603650913472993041989,41378651200962255605637963526413894,354245183993966258135752028319805185608,2814898825899734948486219871193763530481225,34888101785837554388561591849426506,180786690877151461277913056608269049422,269408099157023010857464874322448136472502234062626387,3307889435804919377075757358677,312388539099351519781270118753117085270,269415772397458143863466829732639541073837354066746970,24015403000916416018380015402786396,37484418636611283793597867063975517,204715715923878005484186006542571314784,200727545634048443732645679314963471970,12163171762660448110574715788735816516173828898295849066084,41378651200962255659665772335013477,206045106109543777319787973784808136297,5138008103360051267257311245262930813369976706339531247087854372475219989016254890184761458574714171463671404,26611551471292030570492455897833072,180786690857339584946068513695331819121,30506011845625926320801133582130806,2700651025758472939898859693068292361461368,24014917728420868575359661779754617,76562286963463593531508911330445569952875028645091224418399548119098201486880201668770877711705022075,122151214725,5138008103360051267257311245262930813369976706339531247087854372519821479413316136467832895156039691494596230,24016086405474498940258565040119436,8511596058176178471333381328822165514098563828789143497576889431311938994090058954437588202659469,30830530399283615249872344632401550,2700651024622568841397317967286723029671567,1287202962679106736687261877917840783126101621098421905,5138008103360051267257311245262930813369976706339531247087854372475219989016417228705469959853297260237528725,353584464743682867896637870471059152534,24014927625896258540359344638303896,4437085412451604391172205092505,329669314667782341886993695853505945243,206045106139284562441307294615890337437,252563705030939839788697532302248222366,212686865117708156381637121325188816543,30505942512518736502702754286444199,329669314667782341887047811617607130792,5138008103360051267257311245262930813369976706339531247087854372519821478748702138575374958668107364335460011,26611551472501694331934220267069100,3288119872614595078127415238321,24989711416483701102559725712350899,24015403004542750683297541253537461,42090562382725539981371893721193929223126849178333439976143703019682823732164826282326018792332165410563798703800,5138008103360051267257311245262930813369976706339531247087854372519821479413316136467832895156044092225461945,354245183993957794326849152608494526141,180789044280397931634582743388680101567,24014897915335315691232747059420866,41378651200962255605622568215617219,24014917721167018437698118224191172,27098200556015585089220392424808134,348267877318712142683245419468543041230,30830520495764333570149508827225812,30506011840789780536655427723370198,30505942510100884899502292956061400,69726994908580746189397734117181199883808768343277143618944289828028955850411125351712316555309096665,206045106079863439670147300489048039130,354245183993957793293813470082250153692,180786690570106061398862620982075694813,41468604950067456089830,24015403004542750683273349849849579,26611551472500956462171267321208556,196739779833645886687998519554443845361,2931567749135250637747737108210,206045106109574001498440136028421136115,627198254804693758210121001619010109053952234660587310435529098207991339051901363810152938549287730650869,1341079759840592533127041922650639879567124523192426231,3723874771756449886640411516665,204715715834672573900997489475398573819,329669314529127012267511177946068426493,22068687851210498055109441380163326,30506011845625926320768148233297663,36997412994932974555168432090947328,2700651025758472910881983727260947663200001,38944762012252443247195133672201990,2931588303825807262225699217159,40242836246231619959596413208764169,2700651024622568841394661654154507363720970,22124778550444591446594293426587290517248581389,36348613544294975410161736666750735,8511596058176056913743435394053074262940926222495424355785018955776703771912564405632241813692176,1708154090619484610858407167776993319944183926084848227876623120060549075511216108517504472195777741810826783062713423424345398681361,2901971893439053865579837921443282954592020,2700651024622628290324645054591385770303257,38944762031595994230822947792101146,24014927624687332720740317417152284,24015571418791378817263514471898909,281815158925738261787795402014312210210,8511596058176056913747960731111235974090560856285617232818637976310033356014307109403432483561252,9926833213547354015337638831880123439403967095296716651857730440493557552893187947076873974542362555934842662,36997413005813749779671864846851881,3169277634155644630609611988779,227315350190566762419493051415436926765,40242836246230291289558373325348654,27748455833809861944499745350950704,329669314529127012267511116365095771954,2896650335486922270927977336381814061735731,2700651025758472944737219338763801766403895,2700651024622628283070057119235482987175736,5051103672675887553964964519739,329669233399483760924209034749625671485,1595459957349382108992000183049648198050710214917857086,4753998062509238274873430646591,265865153450081387399248813215248293698,265862475835275876673440246468148993860,372204529363633854591404245344308797253,26611551471292030678585444024491846,30505982130226771129770626296586055,3723874771756197643273661882188,354244615838900884223001227105633673037,38944752128075679929761952311549775,4753998060147964961446329065297,35537218121317955232211248051068761,99640703079719506311526564543767047436064267209417361580269402,4753999269073820598275452968796,351586728002387962581041538487933837150,297767842768886324823232579614715322209,42269383506330724808859309045882722,30505942510100884917547477791121251,43833175063368401723247,43834058120782575771505,297767842768956450637517797513793380211,206045106139284562441289262626000117620,200727545010051708318298544116743774071,33573948000515376852907983584752796164309042760493258883729674556201387258181170765690,359057019408000589192339335,2249014550538152438978930183176633580618476987034201068996170458182142503828962085946797334409,343610791803286033674377261040223231883,359054658098656165780103055,271056646346370804903707512639026108924618447178745347737997975095755336287039862554501009,8511596058176178471333381328822165514098563828789143497576889430987341196551016074812225593909138,359086538053597608091557782,2253088622490821411148816534309095443327276405039050925582242150758244337265271333247163309975,303082807254484881893733984622384095128,27422946905149826026989546490666906,484814970777868088527396763,32291636405231357677767748917239708,26449272401930184010183966302773149,23853123972658047252902510973788062,23853123972658047144816119916896159,203386325559850936588295129537867521952,36835133924360283479665662222245793,36672854840491327065958419338993570,4199325962653197797241613721508,4437086614293694133112160034729,4437010451524300507314308259754,3169277634155644652601455583147,4437086614293658086721343987628,5138008103360051267257311245262930813369976706339531247087854372519821479413316136467832895120010894475632557,42090562382725539981371893721193929223126849178333439976143703019682377559353885789944487077118313203512262107054,627198254804693758210121001619010109053952234660587310435529098207986020192727658316813083450597963833264,5138008103360051267257311245262930813369976706339531247087854372475263559116277064570409937293022659512213425,3723874771756197649870732566450,36348613619248818930112118437978035,32453915507237153225034192329908148,5268813058533514346204580945845,5308427139790646515001352921014,5199430377267353556949168988087,5239044458524485725745940963256,5199432795414176724581936766905,5229169955971864506967905411002,5397655544949697129464526446523,5556111869978225804651614347196,5229172374118651645804191096765,5278660957928441062175480717246,36348613544293942230364024766209983,5120204632899912386988392816576,5476883707463961467058070396865,5159816296010221388152397012930,5278658539781617894542712938435,34401264537855839076652308011032517,2931508511032147689380639907782,24015571384942783979584009139953608,36348603679460730148709631205023689,40242826342711010330503845198176202,197398795728060430382278419822793564107,265862475855098636879760462186579238860,265863855375866753692341680591165988813,15577564092362419610404890259660750,69726994908580746128674481802983055981536789101354414286311808320842556054287823000231156912294469583,180786690887050145741343654714395566032,5138008103360051267257311245262930813369976706339531247087854372386017019520813829949526613126759615601680337,181246185885242092562592982848356312119363031703506,204715715923878000761675388690687991763,22124647882680307497095562130999490022926098388,1484759985806680734566151157740958848232116860325634005,14274088619335996136739946431877354068587585494,1484759992229295328476936901707767183290977016246443991,163706025371154781616953599482190788302644208738264,110356576607101797108096330946540970069349691236313,1229689590450523093336689364671039220353763818457380635440229844880088476577896097959733740979677721272283,32886730854124797821054468377034102546341315059676,153389468671466887253550283499550055734216813300720317689241311597305277332371980339712050415920488413,48552154674371923910623,384494083804741254142672896255161669472520431892962243954214049934838642778080,43829788191502278696929,55635704398676391731170,330041766593454182076882915,27422946905149825990960749471703012,37159692092101738298115086899847141,26773830569670458164952863059582950,8762595218031459423623622881812455,8762981469831269181649889574100968,43162017529416284924488251405869033,42269591506855611425834572349284330,1039013190695334286054309573561934020109636740477289903244311266892199777809706909530980360171,4199335635830786269336103493612,993845969037969559076463646693601009167681156938833901,5376638963953921841557337818364158892787849929326796619800866077610440910177551138486581888610781890943291142561301897198,5376638963953921841557337818364158892787849929326796619800866077610440910177551138486581888610781890943291157955001556975,1676260545301552901382665167231589933876855180138913776,707647313808942886758588106803519180170626963419207819733783551985,26611363294734209913816903898603508,365738202831122190608921793417221963029803759956342308826916745999264110597584752352803904602710888091824226786451455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1316500490208098156471341123247708294774509161019447669137767689060824251913034268477058670589536236892859386068850039479679113469482088301759123037437233694129681055678438915040600771647378613871836016466504102870424826204014367435613138399859007226216004142881732652189905135734476159201933476858220874039199444412793664870822792277484479648500397507019243440374630870127745077651286783210699726953541986268539780762091143515133946334158852966340799232137133004638700831698532981940915881861560926917562834893468680593798622163342114346122494554397313507756767774123919476899724895813244917178642209175868605136884648826511341624653426108704000623659109906632087247945641756377828657565678438142365619883227863819653791784988539593925897504353851391397308626442581959046338588758183778744511010630837194846991586900905932169007673525452043059669154366240948782060120819499883366213244365834755980833566920200902054296921101970397300903140122634316477839274477250225579289574031885805689412288239485195337149315104055170651093074964882744364515657304563893516407119459317619589964055641655185361569892934444806903124312739820155418731387599508084745289841523459577628511298446569404928226170733974099430015481098853653289713529255102480007681952546574893187403024542833373222944947576864942190484376443075714292418917988787616269618877912015276099885875099653543434759220670872304617827822770576580607785542839290724394317075871473754200709774589257382334647428092696078680650236893712579480778769162936777478551386339621762513835025488050528062981068220097808277030108351036695069889786999956407815243316333742116416956641114374403573066433595784648935331213545575173353596429021271075956525624224862108831001209965428875446124765394777777550269093295360139185727091106430433610824371862915920870966770192142648866353860228327524452604935764339756550026676438715958194293936189340043233756509362761231048428238865367699687776710066867868280796691965607887940651943447927944343582249044732731785499091690082755090164712091815606516979766039096795247682005258255803967305406186781778933265133507679578227586492642958045579672188161159790484892739552692759139709137716206931193066569497609163083540103207838836535929635103460307503220528356878698404123640961303090239953889432803869256426181132189548637580641995776086760446286250139361647936295581304299294591837446840592582484193924959072057835181027499370144415427023430079096681507018991461173716955630425714669368645137202139349678417387400991941695939825319164922434572136627676072849450094519851697556315068677801092176739577316861281857404879971396141102679137630236477277781256524013180298850595677540780896280553021181916825153693319841568185667419217691741078336333760714612693727874490762433940744403947703350571469106511900427359230424662915264227321215641105216158932059690590259682668094494592749250964825514531846812041464288727524447915246914406805515624600881756847000385778949659914317947643263737188440543367259352420462323632121640542892313693762923672703008572337271236228898583700801164344836370596181587343451505334299612780724861646297089251405696805838299945058270061182598375420480441963780047858991543796076518310950999642324958567898237638270618248121582107526280333946107656446441542150441382903635542672880853435878096001003821609491629374080517096260145379508325703556664122938565264448236639914955307314922104174700665285740370419134326183600508229423788625200804780328822485932314580787389427559420670793794985248270525629464912122133794418504029902308295441066632760560942905797392375119022515730804917847757315809793045878996690229797215880986030751022614963105792999438451225746290869799840053679897636951472009813534023190224986040191582650542759802502540863571222588145064331506064622324070161210070241181532998632969600657644553377338845134221029914865220293445295139619941129721646248450451363279994347375721898346543725313757117824446122473353288441343108688484665048702229389255674150064571433422352758133398497374368315159386801292974397915591402435308643383689337778024057357518014827081132210)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5449923915134700992836382887024014637318309544866417479916166454542638519370328670036850938241346001113817089,6686856682335079507896354508159535910949128147187002248253572974682139,22123733193708003007256512915451443979694284829,26611551472500956498200064340238369,42090562382725539981371893721193929223126849178333439976143703019682377553909367919209471662147005291584943136809,627198254804693758210121001619010109053952234660587310435529098207986020192727658316813011371012888043564,43242770778445114142980012639428654,36348465030176330114072247071154223,329669314529127011234061102679575765041,180786690887057399443330880924664700978,3723878398533908756912188170292,2896563935017990779398043879188531699064891,37159692092101738279995128829878333,4714380351523042100796253970494,44045426392710527726037711408039189649718066621045117909408694907784731957130240197963615074770205513722880863784054716211264,264535763353474756201991309898597638209,34059303970816331930940065546129795940752185412265556716615444915705078784545961025603,2177945402042579981707936028535229224820805,303081509101033622453000683732127031366,346270140607149570930146650425288466511,1365044001117487929582151035816812345350146132627529812,102286270549,36997413005813306931700094663303254,24989711416489013764852949767594076,2052702877929124645903210152585007542149215,4437010450491282843585693622370,4516285767311230720409042428003,344805887039287623527398553364020668195855148468907540284569215137238036966237926744933426129284366646981644431499364,329669233399488596627505512079257247846,3288119873500074831258585702504,4516285765540217175348414259309,24015403004543193477223899436589168,36348603698803543262541502466760817,343610791872621557239770770623390916722,5138008103360051267257311245262930813369976706339531247087854372519821477418825066069060975268637186984091764,2700650360008570969491268022784478535917686,2700641055169211539279876315016958179713148,2341268975356205881830385299460412090523773,1287202231928277182200142455520274339261030427176411269,4516285765835365080527230214279,4437085405367838472092169281676,36348465030176330060011458282922126,4753998060147892886247217995919,38944762048520955777467745472913552,353584464634741726735062828236680896659,329669233399488593970904145081876881557,359576863403677153798818078271645524118,38944752108731538506212998047080599,2700650360008570948939381839642366060175512,2700651024622628262516547352407702521684121,1595404420867097256681728889255074673556724579534217374,343611846874858987872655140025574596775,2880221736798849270888781023051460236419240,329669314667782341887047864394165264553,329669314667782341738987399898625220778,19180029382980763326010922409612572752151486635,2824649826625844211936448949158057313860445376257290570011191010404253998827421095898483365642602376362834627530573586605,9927157977628895532514114170619759731070949846632756242141096731027285009904352240892922030718433825877663920,265863855375867962913309200400767262897,1617090934604280949211939098245918508556470,2836665593832969147565469073300193905352888,26611551472500808888218682208198842,42090562382725539981371893721193929223126849178333439976143703019682377651912684245937806347772941669627947229372,32845135913175251261533121403582581577479801536558772782340372381209422114682607509694,196739779833645886687998519554444140737,30173966186364873789092914209696152097987392324747197650110572562046096927516615778499,329669314529127012709926804134576005316,68704889768535201986064597818635665707381624148831894268649669,1666142772828292549905123092986169907060935,24989711411647997950219589423767754,25151990495518135063633940775215307,10000865737349224891283826283558478124471507363377173118714600235925287003999371021975389306143093060927496398,168821191800840131848027118312841203530778204545232,2357306247030429951114795393235,2357312293725581489278889861334,40288013329350044786903,13069553010992042246355860416995210182237063697913593569499,24097285393923027603906046655766749,30506011845625926320794537317671134,170161873499202369722333742637078225123,153389468671466887678649934900708888264719986430257449295233822127029447794642317472165911719511597291,627198254804693758210121001619010109053952234660587310435529098202541502484331163609900332285981427343601,520872246809368453492325991097424136347432607222800634,208514903640073805036426656222777504875999014414654324691970595710516244569240247621765682641086150123391941291835119299507364091,142244109452965616149556444025493102848,1211824400103767083453676782950667610795595426052112487457374906210014231791129570362875602281330058993922,91545706755,1829385139413248311540783354949139997381198643326378777146622801014427546154177268061331005700,627198254804693758210121001619010109053952234660587310435529098202546821181186165108692619298464679960838,36348603698803543172465110799098119,22799211179289320696773422573461768,45600675622578395652364,42269215117471162128203851665416463,43893669991815062738214028346073360,297767842768886324675622598228019945745,3723878398533656491556548157714,36348603679460730148707435671462163,4753999269073784573876480516372,3248480404210434936088977514774,1484768762577240275642494071526380411887058966063522071,19180949500520770806059597997942242693285847323,350923493178663382704348382329758359846,47371563053654512607529,213350911039757357404988684168257970478,272548616055600164830173656090850518758248741045657063683277194458440880517134943148581168,41378651200961074779814674208366898,247185130998701046079925612452056285313661125780093500620121256302355756066165485554639159,38944752128075679929750955316224312,30505942510100884899528681235128633,319700023431101727580726954712731427132,904041075565377921905630841241999991822377204750491966,348932491296809660466281005539713425728,34401264525765105032823350836502850,25962722379003040868005932969009477,122688938310,388068877769407265973051720,2700651025758472939902402098495965078397258,388071239078751689385288012,38944762048520955777487551446655309,60127369418428579104744267022968360071488444304284721864856617060782628247793256576744607881560950395301156888918,406205100536738040784592455944290652195008554017769849711612346936322354585946,36348613619248819002176310619414877,844453494795940766634192902834149204031751847892348315320828040996034632685661776810637736145810570191198,8511596058176056913743435394053074262940926222495424712645942793103289175222782711476200531829087,38944752108731390950274806880149856,330042799611146500409762145,3179084428597937832759425868130,81324305640115875754421351892491890241570575015611419717375261170615017951028086875487284047033270961195954741606,25111423198109535113332885581654124277511383157483258131882351,338973910638288843288642360448372384112,4496472679249391230081975820658,138253748573827632040485981406441775475,3763488853013203693685460869492,40242836246231619833434049112187253,3169281252668854067275066941814,3248457433439234608620227502456,3723874771756449818464516481402,24502874143112625009266541457875323,329669233399488596626911032522881638780,36348613544294975482219330707956093,36348465030176330096057848561672574,30830530399284352705286530546442623,2069001871613459173593639282677774916886912,34401264547526065005911029542265217,8511596058176178471363238283774535548204384629804909934945141986824157458247170194170994104476034,658839173112475542384220615154782689141123,1481069051069654847481852208435033685631364,719027789233983730842976135122316324456939700047207941366428651347501486911114257077428988595149048226181,7258416750035660559376935110049177773937193809634473910663,18724300374934922760443149841253668912868263342373085655414072435294652413286908639778046917222792,4549891071638355204385110300131858758770991498,10073617124970685180615155379022699011805663988683098104384915770047248767644390455196405576210165720056603019,1211817838318201635720050029778690461968636189575537099189929560713950176699351354864063873978178257035660,107066489577462889866352630024235140246282740528980237018571149,8511596058176178471333381328822165514098563828789143497576889431961015725160166392900089119089038,435153122846067089640485202196462629158326050184179990721476742938300636995983,2060145019929749903983484871056,1617136797513395282441248437478981676147090,181448059778641439907432735099429429651,16588313339014012774402528109810280885051013435651409114681009150844556413762614963847608478474644,132938378182530959275584872833445011862,41378651200962255659681159054860695,220660610093621954070521570096199377304,350926333013140101358080030046031258009,27016823265510902063684071874208154,12533438077971378964404104006638171305441075612,2444758020084025244966810281832833686610335,170161873746808514122800793972367630754,170161873746808509400434311102721368486,26611719850481367213785215750381991,285804709508811731431063030512051757480,38944762048520955651366955906539946,2535573241235889011043306938798,367552231279353863301967535967615492527,36429743257668148554839500790964656,169496124042945989665566130117869511090,140912934385429305659331146477365240244,70000534789114558304767075824164891908884375831695793037008308156021544452617205878461347153860108725,20690355645787014686121191260037559,30506011840787713996916020431528376,2700650360008570969486398046258649544171961,194748884720298308927348689736665649560902680289722,341258444614200913996833975057638725687079334980985275,140913745681813451726148126357649236413,680645160573946205408298928809460843684286,8762912169371864912962428359254464,3258315008963877428407801323969,63734730825569187176483508089607018530628751374365902544376094658560405778185022693456033987382276851957480038850,3763488853012987520906568311238,30830500683885788242392149883527623,1113222863857277274387702469848382613380544532193968839487546728682084284702371745453785859286454693274061,227292201542309580394006947768945104570624610669878202241462383483751253232569519575146968,36348603679460730058631044003799513,44542469366282470133262180394639834,180781498580257865240080225865226789346,1959755441898655421061963973395126509269624826390608150401687600139116910055912527999886434789,206045836910186140239905811011669369318,30505942510100884899464909291299303,227315350190570389196951915093632983530,37484279964356260222626800415056364,121319088017330268441941222807873188454673724580333,1069699889406013868998261842416,21455756194488672752348221583025641741260071411,297766625527204496884811687162557276661,1676260545301552901382421718863791123481600361447825911,1486409877147907927196495103754901710283257,319700023431096891877430481797523087867,269082044863880938279850849666918801841538424130125636468842101510259692944841975589249532,2618982591947545738260058080837899010875901,36348613544294532526174381055451647]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 686106773456972443808648688301738017555208183706138613948272512276819661027838547898573463684164009571865389320957624645924330702879224590401780656825078698362158262418120087123298161625223734861351156306441373270641747968466636693986582279084240875749868505980241031099214018834737882801473042642995695973961111120397593302122515810252747926031128893306962354992396316915638410966056153966022609805722081695425496762010260176933183410803633799018529145473142618302852193110188116894447788012380815380148708217652290169800091009365160763035583048309765093484735149736530163931993168711500777667921622466220765730471046325044573612775767504914397515324702178205502268274496305717159233216672513118793287713431092225018952992514506037678589325769293751812379710066113185128526805455499106928387774745240319612231971871927110820657650277640938005083299355483743028118169498693238909377288576998663056635102322406467096862229690489613626574700548082746228431966300514219092234638577617450575975029771936266304855412807902090278404960967680848924627782339831748227436066794879460847228881365011546464420004957989443909753929454770148854532505948060318372322207522177991028964077598765123058254544837406761944864211177587010000776442700234857111802788962887348759347078351860341929796147819341950650274541597929636245275785221979082278485318723707347047934797161774622189440391905041912919227616822118859475202273423093208641972031640125638428739225268780028053862546384601518856406846455036187112633699133426439510745109691994062173827135599370239504783868560028813113218673339858167461258312895433681933808217924363330394893896696000426229398577118653132128062274905860748310848793039777751081707967967237889495109886677850682992159705523098856997599778770506961644295848457422785894495137724185293441328287162190209154469350054922449100027011553930020168680835643454302049510394159636993721778102531986630849532485668370719804041172321447367123851731536232119146120365980082722246500480834140373745340982929868170580139547682086233388009709876090947828986137204396580813177954454392916048277806064430113631826899243872647361320556101677820358776418582094923273962855134433832851144491933574288562520544501361922766363729839187944601837291210819739228756967217503583097851369363482040649272773602673953194280503078292978219535630311462797350104583090453814055437208451175847940765332633858861722548375307337382377944016301032013110803921261619774828414415991581052274876562704583967535668259295981174834395907566287875509372042514003007995221774559852817427721986581258569139182606620225655165598885278661335208288698925799404070080690164775364066655370128788547707971731019302302703723215868354291400199658598105012614117498373334386388109984775216940004446082998852002187828008933344293951725271560284251756844770233558883097377318769980072212857130631143917264892428238527627635794945143278049623637805095451933006774857686821492023658597618437317888215843220864381824933934558415178645344421033053702240176751554993267062145466540868226345310600945540375642748477658687074597206839039401741099871335075023176892505799612340676237498982653862636215374469046357361716916309323333183056449396607923949672674111464635079116652552923600303827460608268081854228851944826954467284542622307028116392034790587684200981359123270527749867401304512696787989859474048718172988868151978191434193623222719781062728624609711107859602151924253346852196447351966205965954496250653799488739337580761006068277560422576732423384333665636872637872561804419509482316382410814451599106860477641231867899384023245193857269096372883697633860826902152708664536723879632213458540647522159562502991716334701156037809440556232700356785646222655900161261005484528783456515508870447355906125824888298885812480052935289620544831098231544877956112858744957463293120047200593008226236570251228519627552854369935333015896716606258228749827612)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36429733317878731373643538887614977,252570520663333108910138647590993306114,40323728160258669763058077469712903,69726994908580746128674481802983055981536789101354414286534837550899345225764841838932516160519807497,119640662023889903903174775599823692303,30173966186364873789053419488727347191646548760521333551090011060405061061419425866256,30506011845625926320794541882090001,5376638963953921841557337818364158892787849929326796619800866077610440912735625024165480355806909852749375090047078998546,24015393153007870083274670648599060,627198254804693758210121001619010109053952234660587310435529098207986020192727669197883419817200660357657,14318020388172696730525442357800960131483148830,1388512247835225678711245106779026382823990,8511596058176178471337001267241476585042726263343492808381998604032004463271122108384852091970111,26611551471291883068604057329115712,3288099321908715335158465962562,43162116570670403235581058788500036,87498540587378653153371422466033676779640875799557286600528401145830080944076442513092865890053104197,298432375498538237910356945134169793095,5138008103360051267257311245262930813369976706339531247087854372519821478748702138575374958668107364067025481,1229729234503449720368311358303895483477816529873115079578423905807864463507628778262675060421147364958798,27748455833808976500777612638626384,30830500683885788242436133570355795,3307908780684068553995091124820,3248480403915251002112605725269,8141538270703694148443032259683362681287707796082877309526,1641610017960585054228525227341877543417150814566218091842795275219851055887559134401460230707979343935585300089411946815283095773783,3248459852176353591022632313433,2177945404801116462586411520497713007829597,312388539069637331913352153700063978079,30830530399282434243902862874026593,24015403004543045903271312713065059,14987908427791193491983169240438849715256566374,38133366592903086007874649097708136,4842270209627090903693040945566626476317774725721678076432020644767804163587785786867574866989302492449607570303566226033,27423036036831769076487460338377331,24015571418791378817272311907099252,4575714142751846661379248824949,285804709439495551859429021114890134135,571203542291073097448546862599868875745681259533771751217748472110553060008907217389014092296385880662648,30506011840787713978870835596468857,8511596058176056869279273016428313804972697211945963260213519255586957342585532998197405232931451,36348613544294975211974764958098045,68704889768535201986064597818635665702545920870373377569825406,26936753373896624423361110571655808,27098319412768532356438579984409218,27586176753566502289896292148355717,41378651200961074779814672329056906,180786690857339587454825707719830839947,3288235932887478994295941636748,25963197756447100751516811624718991,265859879706664532434231938141869580945,1383005126336948828372125906501576659367258981229044370,38944762048520955651369154930254483,14987908500234443899661822215098082563570672276,40242836246230291163457577316524694,2700651025758472938690081951870983779820183,175401428183101427229613827673078337083423846736538,12163081962518817783158759987986129997195563074266295968413,1383005125757107670486143121417187425448680093708100255,12163081967999850429120689927180798771620075045264288129698,1252389994361261591570544992900283451417253,43486684641930401233451228752945831,13070103765463135331502226614322835946057890073998031692457,1484768754816580953203871984383404798074934614436520622,99639967481854775027659686119237736557204381254177331662561968,12163081967999850467243612811252960265038111921228365701810,26611719851690145459447255248675507,4600154710257228988105955778028643417919214064666776281438949576231657441111283078580824174011968451724464794935323796150,26611551471292030678585439728968375,24015403000916268444427422236156600,206045106079863439670147307086117806785,1552867664385289077588216456576950130934300211074493168610209759219997784458782419098098901207372809733934813455297287916957919716034,10073995642926072376561742381246365826670210070117127435374550657654114529971530249354431007438982399535358661,225985959965216786758992598853825110726,329669233399475295786528078589718864584,875470296023690603337077613609163003635685504832145675377007272652,5268819102129108300886286181069,180786690857339584946068480707029902030,1383005125890874026729080467310815207747940216016904913,2700650360008323352466977630651960259945170,2700651024622568861949056900735418999677651,33207904660844987032277,343615579333458902830439810956124037846,2971918885459922677766171333148939770034681532909810066619343553770150825169003224,354245508532341465924518042068999906009,1236409098216937038785345046812613154408076587588633381096808839424141653823750567537694953872267515273951,24345959509687686576260477369084023015339248351764338437802140568302597607622012052193,1256646908954332454492092110935390591687962512395548980737544800062743554600578324297830718539217196557026,18457473108456721245229465348244772729321519139377448954058341206986547660677865597683896687272681,36997412994932974537154033581466346,3268310416200443119517873316588,16588484452025924923140155613040848153655522333480416404270943715486332358568726228258204318442229,218001829652820687655492902081750344446,8544987156874335700919611567912862556523034599436249532640277071784494506683065187808450616238851,679765931634228888660400937090100181152508705656584089797742231318342899353723452055728095203534774014333248930325290,5449923915134701013207740454071446084885664041823625706254845509667585857426634572449128910860437944908489666,1617181997838030348923637940496778943112134,5449923915134700992836385315604699096095156092697792425621569712452591662786503682078233714418228211902161894,2177973983284185192088931761632634967270375,7418055087595844002926877620108784178768798889711538907614476749410800380189571134895316331293742809752732875600888296003618853645850705501945439231]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1415304318227101861397104002483883245807216541197530887557205969043707788218800722396461390288634125732370446416069499860602832594432945608689793923041674451685075196312673745115795584955544454985995492108851668865810679056452957048501570960482260654784363517392126346181921777594290362967694086183302543233807890543408008838978289936606439648557814114352890120855502975799378290176238584010221701261584215212543948485980348727937344794756297892264867548651481482100302478153398868854144042988435983983888829702882022153729400076345159937580034979545150728053606468660269610406844729718835819517393416072548595302127790883270744169322370549282275285069438186512918376043848421032665748355437839454958560764501282289330015309064176013595139693992117054318165066206223221670043222407018130301996395133491774459459498784679204134684422518565117763568178262703133117999429751751618026257802738863211367352531750099266568737740641274384563077661764947207344834103018368040745311461876477171311396324809727504789308531369580831455305708934014635240191813862062860231890397234369873425565335125806742933726821717802250830218319902675352220594133275224076724639545624374499752362559980800712725952475806697532648626637304295495681324327287334001372669293475496649431986679581881558153386051395350236691599139012190124019639422455356598473403300037726375380811643353293886302400174314746568691484367243498017713367715463510386096968825236673144858429418050254138625243967447826162527357794807570946756632243983369464702418203953226352819548048322016163807100256743875082793725825513217838063784953930000317575674483229368972938702835081468216923596962494738992107124089406711739450819105163868610969285061176231655682457302682255594251851650564986522274042427643226447641646119287188903479148263773755381862662943065198413983442094591257773860456491120071064112764509537217085752231607950894282995106196764217584761834845644150125534086219201871761930686861082376193469736291408133664799921293289422687300938633920849411097155921573099703369077579083083518733828326326110299634172799659763296180327854011718502764379258539489832356001694154696564142933344891590732381155855034366185933725525885589194785129673650421378657935771784210925271501263727876165135980687495337985282751431717433717946166478697166293027440225541068397723928174157777125932995261594627798048516483128435321423549919216088019069787289874499804960407332019873184377589478061775712211695723362003612195898252542241887050882399302892481166093680077031667808486669266885568401787130529558653274667016468542640151939318816906823071950015541971211088062535293271034440410279551022550659658484778676764815737715520903959979059247243989813016453109970016199234222231055320262495110264412022138385994772285991429711935067612766500082332151266254488264886411889531126717548896648224965804033992943845717131807539524441933005670590176612933683680749586948534133829295388885586642078577461464393276899679422612837335926136107420362637418132744023241521286528614151941338791901876942087763065853384419968536058846832605074932881374587277607452375558972273774205048091009055269309085055635810276002267164910285528723507649326995717945593778220739232350)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24086193326660339994106163699384980544496772220,2249014550538152438979261804036816176864148678423067964842861671187153037571962619066452026493,18423931274070397597332970005461769616724226371842484076653244851636306266501951375000224742253700,24503042583965442486148619364934871,108527871264158451704777101985242936918648593425713,81210194753627493870800496657020089329845885794546981281103597420321620185958691435730078755794822516,2941519630319817506397317244279,43242859934308968200162970861479289,365738353211261845121408555931916021925461491154510316533009764729716757884821675400739417525212995761320342329599393,223313615651031287256561642457706503139821322318178137301374426024375004610812993506125218,36348465030176330060011458282923427,45698489969983526955536613956265224374056150182508685232312646719426901588349819239005422421941162681441264156561472976168375,204715715834672573900997509266607875512,665273915421716429789597520388673661782020208113576352528828912864478127212201630824049861041068297004496,44645776712783470533315658558483299580041298304853839295824492691488256095492265027071421878548105651867365778936,4519456945254581696875941114294806349994577018230881740529574835340357575654379232802867664508928309049394534388777199100,379288955417009645888719076616969907030946849387689393770601922817280981610642543117585559737009135686995089459095039]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4149142367819643427140378594337258260404854364232251769281202826249865368537956524599555706181468123982518804453651964359063680254581754138486921458860518226325440765613047427867339243423563096520237029448677451883801869340869763521137372868882359491853774052217325244873069378920125384764511425161899266345297451497119495090411369614354777789339214188313114335730196415035838586618585637975396506444159607487848514666570483579620831254699864895976999246530060283064058365749276110698523821046676444953104280038500025634067933225164577315433763823581268758856927112776465806653643057708956938173559881044920403574615640010759259267783676395737643609505684938581743565960630526576101767195041735388312312913338483609139945032880566198454305372043395715605545522090217780991619956163873432524672770065637308931734536678114553588849020263225145443673301065637344664099493167258266378206990291957175102290182823905631616303505235553009023109072590849940397202384415492021856051506234493400969267613462903176854636294727969373330324214155981662687669214545129106069282469914083958257895569163287721965739463125752994541054399795851173179275345003162570826510010844536883382421585467678116477039194893045927629990737195540604956005707243532005961008817763341249749311506101946110070617946451637831746834553720712431677537301762037373914365618097567597954476793134876425068951623445919113992500738034683464121169681486873776984576383526891818571245882999210685326455043840768935430461843887568931664805497548253681272257667353208626866520627647287950091904611904817460732008572651287260211428729541124518795418129836471355501154702114351472711299441083324344241472634905540610807870471509770476876089260924665326330056077369243553464481328626114333556630463369089375960928167375386282210302951354958445016459540433249722266125661306192174300522579441693884252360568985521790259263863886195165507506285713648857344468323945324913287671344852768565439741987008717356032885608530235900731841471260968192768921258999211765639041645758110927075433477415672149360713176208262547295512604404389570471234383587330871456453093928963534764852109209199030134100117157003595493550754154603807750104319067384008454191542272678819512433087200495063749201284354343922754802699112017543549697591354786144259227568431731517931160187341291148329410155408380268956513520251407933579602193110630392544163538111381754299991569091786309333807032312424683334959024314007875297238297428100747610162735244896842461957749819015191342445618342167296838382808719111630361921794299226993968897950153241558341706395692271738573168908058361377566344672192734235289968561706891667594910551579971964787865475252508293008352467755033913799112273233927480114581865757331956552737576078492520659788875420785201273984855087582435916616113309027804996488496417324)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3248500954916242623680628401971,36997502145960387247928571922229044,10348721929557946407712505632402277769360353081,135891462873202791858570272017087122844592845609785777814146913114650174013237995657491978194954758030,571203542291081249072439786256065985671130602581529915655371802476062541624745718563499106715242212730769,353595011656118440685056017081438381970,10294117756187306974371845513927379191287906136956549566263559154150066902227317778972327282228105458102052758,3367464108536527704703445378969,348267877170094058631378020885573543835,38332820835930419956952487764047401407429852334881940021770482655949622525691145302009984652151976587178128025500,38332820835930419956952487764047401407429852334881940021770482655949622525691145302009987070594001718581624154014,4679299418448537592401426729009692554617901896347893069063779621087600405967913956966313259586393383031121823,38332820835930419956952487764047401407429852334881940021770482655949488693995370598054116767593440482123615152032,38332820835930419956952487764047401407429852334881940021647817155589651638382292958800616151481260786259985541025,571203542291081249072439786256065985671130602581529915655371802378061219951515441086047219759497120688034,571203542291081249072439786256065985671130602581529915655371802432506398496566700702939202544317728139171,571203542291081249072439786256065985671130602581529915657199660777292977183988252252261113573744715081636,38332820835930419956952487764047401407429852334881940021770482655949622536583504275768374728352203078311214163877,4679299418448537592401426729009692554617901896347893069063779621087594961450286650483850585762581850550806438,571203542291081249072439786256065985671130602581529915655371802476063871339539145844672200889649290389415,571203542291081249072439786256065985671130602581529915657199660777300952957611153820531944895051422869416,571203542291081249072439786256065985671130602581529915657199660777294306817652041118827526067758634739625,4679299418448537592401426729009692554617901896347893069063779621087594961450205520845435683932980882192836522,69726994908579254037163059845711179891495434885440663532149878231941228205865089937983179042123261867,4679299418448537592401426729009692554617901896347893069063779621087584069091231762457777335345734403303253932,4679299418448537592401426729009692554617901896347893069048805805081077513842814493376898824395923196150392749,38332820835930419956952487764047401407429852334881940021770482655949622525689151135448231181903294632176038029230,38332820835930419956952487764047401407429852334881940021647817155224186993400336329783175295632907072975864440751,4679299418448537592401426729009692554617901896347893069048805804991847309129785781684543638857018392373733296,38332820835930419956952487764047401407429852334881940021647817155589562408177579930088918959854537631195719641009,38332820835930419956952487764047401407429852334881940021647817155224186998844854200518190711046900791883887388594,571203542291081249072439786256065985671130602581529915657199660777292976940559712046113653994175370209204,38332820835930419956952487764047401407429852334881940021770482655949622525689151135408611055721790382062228842421,160038985923259674363252822975713643098237623073631513243664459032217889608280293554738666129606125825443040615143132284671085938438366668726,38332820835930419956952487764047401407429852334881940021647817155589562402733062059334096503811977827889579141047,4679299418448537592401426729009692554617901896347893069048805805883969679192049734016753710031577946234398648,38332820835930419956952487764047401407429852334881940021770482655949577924200083626765804286337795136665291958201,314022468287942000287354779763076312426009796547865784302528601773010514049810477278323936676798433107360639648638906,38332820835930419956952487764047401407429852334881940021770482655949622525691145302009979815710792336915222865851,204451309927564078541219079474652440257116690698383215505077206902729759022776475982969329953513244303904584443787519859800254396,189559041062657358104030329171990982780065943734679341871363495995241666628765561795382294328713701929703200261032292530394343357,38332820835930419956952487764047401407429852334881940021745962727295768303957411749575579705214076761223190390718,360820133009084643131700931854657041610490401759601605913876028666469764105589104067820981149102019228616285666689297160389896127,4679299418448537592401426729009692554617901896347893069054800155027839338438713945887056271349727384798603200,38332820835930419956952487764047401407429852334881940021770482655949622525690480688012092194215524683647987853249,4679299418448537592401426729009692554617901896347893069063779621087584068426617764558065106070335956866672578,200727544703075223114788996453923891140,38332820835930419956952487764047401407429852334881940021770482655950380761920254316955186942183087235853117925317,69726994908579254037163059845711179891495434885440663532149878231941228225676967598083387048320935878,69726994908579254037163059845711179891495434885440663532149878231941228225676967598083387048320935879,285804709508811731578673014104212842440,28272990826268420351499961227498058421325930315894419997767456592117639129,200727545010089185166370624409654503386,22123733203013410254319563146368901555558983643,766340951912546709716622020470322965177190093836265440,1213340774788397432610658342532346049129130472724108123191452226398182,11683906018032264835495076441892839,38332820835930419956952487764047401412858269112493668060640707742140865584718578817603494174306277825389785098216,194748527886597060954438363504550474099199276328938,329669314529127012710233048909237200875,20690444816158420705978735043028977,8807876899151594554382490163418591894189777254666584690481054707863220645411381189880874098957274268750161919]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 611925389220923815434172991219834315578118612412850265518987735240074080806934606881498649579305139092306985257228409476871433488541508723109575801481267010409826776248672289297846859529143056792629332569868745461782982307353908919444020239979201655487589059081977883033813855033413036482093331742277032436895073274850128073409665112498153305320081091417131258174179414498805709291773085838321034406409096615662703981058220651094269763367484748576439974965396427395759600085189519838619459296397321585269596297440458688718009416899954819992345743263296614546819955615131945946283821396114554365230096686576174692883070479660025598877315273173915287633933700386624778517333876062409922700045347911474790823110118445813356493782428030737610436563569255492416772361020608563670728979011401856744486380823783828720573179673439717961863461552675334551827551376923276395973245177009002894518921001366191053761280287894857667702072793237425018714443238368294525913511985559524345205850106963103793578879342673243793203277983155406141787540572285438952163135407537796453205042742766275297214129472153127171035024745714104929811913893177124344163058259164633441579323645082348858626091547299951948224468535020990130372376618438108728591486325824057409450348572393073489721873477197333652899199644947859917780657620291249689049258009884244959011609833823343496285843581606495784715420266846867066184333697591388543510139439465425164500539063726240929898609585324108752229618632873335911321517634745134624781279607166734641176097697446028600496373322059388454193250679092552045894894193457614504057125259890411214137358889979853366944283866966565288485098372009309992328358895337245126863466922064135935459347007027167947552100797097370846707489315016879474026854632167027911558094100972991675332364972992093359718399796494417494492355747810829086893969290956006142460649715510795826030443106993363605521639384941216112442752349941968476545762907780851017715468428407689891474435851620252153006210589369607892913188018733856469673336179662258267462618777329892264464917071206865577838526098259989789224475009390762464101610109719944549586061195181682175527826321086921502774611624622981476267275188982399549382611638262658038112158356483079737548551145702422663994799234348436674873049314905763370168103335496703135765905601881666885665165999848788682665906100994423101505351673796827409076497532898787731216187912978334892957778691216067345795012944520013536814880727809377056849865793137007486170075175594482167133128340327194777918961630981398000911277887124394101119871347995544234715723033631501340536049937575703868124976026895513377274593932023824950743602102246940794661572950740954646249255510549697320667825365638934446120075189113587085999543381522195566283896284325272787868858124390638051054017463775210529175359021020551160310082566374021938034163919816677358194233599754191027566585859846592736556430987302327420152729645413122597758336476898229647693326000361261093196049847874377892270821039413527756545336)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38944752128075679929735560005953579,220665883797433188340466011341791078444,4679299418448537592401426729009692554617901896347893069060786465734346716791595109323448150302444440636205131,2700651025758472938690081447459029421303905,329669233399488596627487493281627514978,112497825749082582939114511650876170894565322913915353217640563,618778016708024957089659297463383563821025063693919236672551725178,30506011845625926518957323532904590,8511596058176178471333381328822165516709985276268967679473230966103647720501237754455550549141660,4753998062509238268276360882335,1595382863628683746732840535666752228087485845148379296,329669314529129430709013854405904574625,1604408734238964923575778960157139717014373053010913447,91547412648,314022468287942000287354779763076312329665350327352852658343793941493320726112021095433522993312601062611599486986422,24957435293892099431301157162433159211073814782517482361459619983243378792954002630987730531200496126271340870604408118945994,1005715116232742672281066731257608178931999546585253568186380201324880349312217679355911461898538612533529,1005715116232742672281066731257609172850878291826347013634832829279944547289800256880898993322290709637414,1005715116232742672281066731257608178931999549397542271198578167663965814958480148864440363213351806937385,1005715116232742672281066731289271513963473133608562100672521114813202015755282538505258971647846905915798,8238818232178627971326498662536444899609065997843627152695392319984518937602249652974369131517205557677238775,1414231471167538989502574238296121425497413906279901159412727795313404118274945462857267583368680059075816005644293367727710846167551]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17715613076073555631699242706869317685762038471438533078678787209044535810287338347935038832181232451013864739706322099207312340834458500999506494193773877685254586099702280325034933242840362127066397857876829933761130887080757241154125991115266347230913832936854711939171978419474205139724309159090869309847887338587164134827575523666998994340463890229190967406010929441356975556249635587345280976289010764592231549183459278132547668920481658098912231465007431938979969596953798546290911992830328052954865851271923199484027731741589925643910994774246300628457302230429579106610105750132384931574966128137559566685341332026068107789085525608655142556029678532925544311379540462973486632235546276182974443087751642498015402983662933456786406035651008199617330248889077261283784004922216014211415708555834867229284728717505670715999858157705456265046423687207692360044910950791081665091691923796825272397043407844698830633973352402976238391220628908772210771265883355032212910559877029726740077871355401773389128506108577676653748493357605023954267080196986453031134438730940980683627466937299773330382851410669632704670290501836201209968566860915130282837509607392781484610152609469561430655017607475195868269541738321237231773049158867963822583028152104962917387983312014278718957042846923010847226566817585841452279918138035096801933542760584736471414839368788385249188932629191157596320559572863090520802861279819117000163754333981462463728825369196529794725131669534148940323905204182889916953964266367992710928108583543495656051537323010942958069106588097021958540630034727861166935760328329167243394678236112728140872180382230716492863083113208667543238793797972322837078095341613346219878283363113658908685123680145794041664368876791523388124862013662834241742849715373558894061015711606401228936679000083223426224831516862559592594825541272832784915867598685322503373684665226763784793395513532284069051639973324480584733597316114717858017889153167489129952532593529900441282769581887775507015618828130237567549849973022176577248510816092889932230559778427046250218008723133733234183280569226084537803143267283005666289437112067893956103798380707717614431983396404165592105158121058205205923360898566482204765721783829667825235539235620192355006246404223694213684059590821993637289884921454059676272723916999644008070848427166079581491758791209311307248731696365351564965567641572538968177683604558903041394629723853636360318471605412777958001065330181645633297205843368370080869341630367406446705480128525457630310933872740906562673157157178940031741331195878631269314067762462695660579505896336261956637104953758848121778817072295758772431806124590043716450325098326560042054895573103145419151072193687450205960049788329426388573026360931986016850682596689091728580101940951437818890665799313653417792677066477134152620)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10147009080682367468986701647501888171463690433903726961453847329286885938805478931842139948803367243933133374,4679299418448537592401426729009692554617901896347893069063779621087600405967913956959058966636802077899205338,1595389806252153703421801825166832420255186735115381532,1829385139413248307017654491637726445435892535339449899463265421601974955517970393701499906849,27018269284664255518025769112349474,993840120935509539604862336387129233555612997765606179,696981374021534847465200782327642183871270,1039013190695319447478446703375619416862897052457230390373355444226577715443306787562631211815,362783067072744467500753336566032686750032309768154638196815752933354930973480,2971918885459922677766171553843264528239654339149881884309364618026705674870729513,1069691426925276478632840244010,7339766774710519918403701429643378690131350253420977644403916229165390570907325690833580892827752923316464427,4991224191936686690514218707963597249159171796559526861832415479154505366178319290261019407763136060428757804,609280296867271324525661463374462554829000463447207868876027280170225711665802135456033018845556421798701,7339766774710519918403701429643386832314804916333657164638735422235067659384098781027417482673982159200561966,4991224191936686690514218707963597249159171796559526861832415479154499921660448575068361396022393060854967087,38332820835930419956952487764047401419190648992659397497867260958619447515846005527139152426366996228925858884400,609280296867271324525661463374462554829000463447207868876027280170227041218316476448774584475389777783601,3763492480380742175149576858418,4991224191936686690514218707963597249159171796559526861832415479154489029967224728549795988105959182778346292,40888108580345337368692479655637788665111935357415644052131147605233707959732791869335938042258670955833252227893,60127369418428579171563122111820779781743888727961567017042039363680801482609093926957156111697965117839761320758,492563410275766920573445096340035827972045936459488123533298249795112795286851826752483823863823752092052007885581111,60127369418428579171563122111820779781743888727964858829625703905260249191955254798548422844530729168962876189496,40888108580345337368692479655637788665111935357415644052131147605233574024589848474449589514467865954210998758201,60127369418428579171563122111760071387004018149161537922823192693873174769832829126308846912765486193587888696122,7339766774710519918403701368949808956185936589246399250844760284715521147513589471348902308258404921730247483,4991224191936686690514218707963597249159171796559526861832415479154499921660448584971881710305435261658573628,334955385490189003724328793338984764744596974447948956075058361182074170230830591948517531320212071948008713678334781,334955385490189003724328793338984764744596974447948956075058361182074535606239924674247082241420251018763627393035070,40888108580345337368692479655637788665111935357415644052131147605233663358242394808089654970822125659110240267071,7339766774710519918403701368949808956185936589246399250844760284715521147513589471348902308258404921730247488,3723869935315049426203943152449,4575717769086439512511479327554,60127369418428579171563122113702740279229747220080999829646711600515581608884968647560659322504390478793097194307,30830500683885788242436133569866564,4991224191936686690514218707963597249159171796559526861832415479154489029966251123371219136510398718751648581,40888108580345337368692479655637788665111935357415644052131147605233574133483529202657027166293060194429097323334,40888108580345337368692479655637788665111935357415644052131147605233707959732791869335938042258670960232372480839,329669314529125802308349581039601462088,2700650360008501615829978394264931558402889,690804753951376644110224016852835324697380649839807247124856670447221552597513296459236281949626961653701571952880458,26611551471291587848570910898629451,610794833435407353239317048901401494127702490069516270112738392290805093468151785815449819527655861992791077160069964,4519429850212745938472944182340191508091967214190315335038414697672253161609331967981213019000236561947756453257130650445,656327998529531474799479714155781114842278597872682755460511629260452607188060761833471342957494003052183145655937870,69726994908578258965887068188460556121298981876681121974822811532944981406699435667016425598195084112,41657524977319447509379147341180510025884494834514,13731926387110321368124134350590634615138937980970755173208,19536009023835409468170510617152544323515334847855409331502009157660213287760779211657133728827627759299785195869462280873561394100939609,2218308390974284643887036503053943533212839706131588971454438675101462903370464020015068376160758625467853756677743576509694322256730,69726994908579254037429881910955351060755073008601929399842357090119608155385547283685063083480427358,69726994908579254037311299052657158716631840222581139130720212732903002168736553889561292651406404447,5308433183386240469683058158432,5120215518397971807012783369057,16588313339014012729938365069752672514028995841545151305005542131625945285285801787250146492296034,154207973622649109478481197839203609443,181244044937473800445988390233830422494896011619172,74559475516588111207387283848088275671777255652391877627074214505167047203498537386422192138230484497053924830053,1039013190695400982300360888794948435419194715941691966334502873966693343307035892505992244070,13045140875029374798484305082774357634208591039483286793064,21807646311703737474197002438990900057666056883267058266067217011995728010528685438346084182073643001308989280087649782099159067756964713,349989392016425210086472751447848120893941819433914822417116410240763877544658522516009842208223050234499118799373532416375368554,60127369418428579171563122111820779781743888727961566816174783831307017039863832384311830796422590894990656908140,7117774803254269292195604666134201321483015971142531738968190983154545,1113240908809296669176996273481075705912712806514758490158707188145932300334619243576912238804976867486586,40888108580345337368692479655637788665111935357415644052131147605233663358242394808089654970822125650313878809469,37684225300501149222872510220364295607441649352061909687974294870598792694800452155646529785774319451381017431942143640972158,30830530399283614961624373072931711,351589486519064218131366043956168502145,5013510074847950321136975319711404528066677117098928868747691324547357067001169795423876265458509806736354795292874353540,1256566527356656740381084018784520521700050494358661504379341226812204833457966266290337146278105590541189,690814674268660637768638275663859065394808697017953538084665352362113232128729376044080198366655212881049877869603721,169715754083246156507215935200038123394160824192568699760554804876800791431904537729276524858865115807208468937586027129619701562355436596106,150110795337224424820066317387017323618047358794540813960076582677067099848947833404122432086159141775,5890275649404794723065661713245713823113168407869108120193197804879295099183457357655281456751682073001044889,3238213283663200665748530054475307032919702182258285812363529797194653548908921834002243401395334812167784369200830720927,8511596058176178471333381328822165514098563828789143497576897408951781273353823110502214763916192,87771946927976529643917985244423379450310021978418938155081622471630351434082391005772659456729000869,87771946927976529643917985244423379450310021978418938155081649708843160253348492783842291800896285625,719027789233983730842976283347951234465016988362560459492400408490405717471707371287987682171800441170921,9560021259235852044124744467754220685564539814553442931679636711215982151351769744333088383223460655450401791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5163138788235058358060887514923557506416121322837539302954183691597627792861080312635759998234561842902362779482387649801925760396642286046770366271324115444910668828315749244261526379209856725919057189175407223472743702918806034770141744676105838493684703432896975726272512236837572091592528121493121184943658423964488920777366054433904688171512221590132455318966938580697276885041454366399400981673040718221452770292516409944242220111208190157822839316402199329141841346067453363791834426244164484164730950017015615533888978993611882707528306620482809589793447177501674475824304952323906422358086053555597715224576488526201927718285574137606830252002800534086254377144402513105920996722613360348068653306019919398707534397345962843521339437613439108652621673606714176676902703886835652152299584761064463314720053708266802780766924319269297755296622897147461081755572798662419067581334167386832508698296531412988405849891382389947680432022156911083989171276606166356525252141186012210072844580800685450712740248260417606133229349562459054445102822876082078546734445293038756553395219532090431685600845233935536481088160793729414467961864866792427088562213063048224773544774277105710292206274381343736059289664699483523634071049573078073557044872274131794962505243888200094084292035461551553478689912950122075195960663897200209604286235597905906233973599901685510523155403401887709601254502459606998931140349196108109434313570718457492078070630470223021615527524781110402973712745034693002486713342194129094867208826141008114444750935227241132648934926037672555990073596871907536600927547500216653590496949808085484549947999236447656141786395015667682124175089805757390429238795736764232451990477891163341838465693848182705113172825638108992233590913878076992871448351452663338297422415432377556689678632933373333192185239337112078586955275262453836842948819708414640490478386694369067556510890805197884423558610053196858251996086513458933029024191369095020536524162361042570431717372722878311728244844350577123123724246021685744166347340534557793219717421879975449829896548292335243550168461362258786921166666883383817684223834794353722010641358807437653104405930399821597709463533497322629847561525032062072599882666519259346791243067760630538617207367778931895244611303031951789095095039426140753272897640907277688795598758061834057529656909009286525586848720526345744785580161536379443003782417625756708351421986002412799765990643176272751141151128879554085558703278386442660451596706457592242900085975004072103469379265598659221289945242755972013424652675771076813808961840022502173371615790535776377795728611110313867114711983057000931472750899214988934993839402830189588309395950936841485037599174088888225562889113600433014731168318174570868697141259427950531146222970708422572178264982129931271865141411890724286348263860664630765738717411922199889152738641414359285958295401539363830482327518367404175262379175912924704394241352905795628330828393403166054701946308290415657456993185661263479971891514742674884766590079114868962445686096921611845404239419565939181557958177973441714996111626526066462710441950655211380524)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10714348990231509966298582183157150811805422604787468036508987118118939384043260620821857843653741,10714348990231509966298585275314762055440381843312155961105364998648134861583504680571771690265958,10294460437132860178416060802596306163262458760236560226010531188407140517900629831224483836339775855420517736,13070103765463135331502226938910752933639117512372444573033,69726994908579254037311294528313911607039482961471430863057881695651483713761187983395850871690603890,5890277890243496068276231539506897921108167721204011797147205399308362095184735034094165916767204716736261497,5890275649404794723065662927354474153818088516368056103936986538107477083345642197276506268441411197570493880,87771946927976529643917985244423379450310022051984711158503097926889611127353092660691777148359388639,719027789233983730842976135122316324456939700649858753810457378189842483169248122183384906042876744543743]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 536127998574847534703840336055338376134004858471636413090865700592087433248321178841432423080119812999884496822602276067107584647352976431881264133286206912508609852453307594131745087538504621046135556882131721335170230289383777737473873496795165227946237540829095741025665727060064456444238272851074569152960712395688732073312912255959455692492177812133161371023513181587822643370617906627525161561908983864945765095119815538867844601042061047633699563625030443113449753383257472278156615015176966160525756748241418037455642110908414680024050581718975211955945594002455955592310997383874994428978746756648262994503963115096384484539391674937502342648286388177702396435605584278973375284646605439862648643092247596586003409191756796892328561416442414678147892950061450268918270301665152630550838767842909335677264014820227948170756453287182526468808776266582094372137574671337292916657685360697056856456295402303789147150050917921646304686135990676106863599225876491192480855249425578831872563676965475129046995014101184765153194309571359028561783645804571302840944121973367043475102859572345488072778094205583205989184521284442329001621991639983045358244234708989074942521697319239926570234349195400706925542440284592795789973869962771715212591416251242640186583092824979210460154251354489842878080327177952057195919128681132684879431421143210201187997536514178962313399625449623945418004254908979809796748605071142256875008533852265090370736232652410134932188137457775634369678964037960859442710453441924373908095123716116528684658734344844039749975047342458604633313615804633880801655954311000897183092182382726306557491561843740709134355923529190996617024734790402913311082377132039163252551473692926665017130337222352463037706735176833210313529048720144756394670317812554008266200000896440032316724824260585666263001020774690099996962339348775859655969681300699928089427270381738302685973889094755053562829999914830067030139702546533842036053519895023650107912083199215119035973087360524004860264673629843823254921851099576313615072189257522533855563239894743325880280194563923440861026197581421494100385805144066675199919889544946200373921330194175311751001120200344136070146031073129512801847679778222448825736248333172520320665829282587788727175001853844333293796291226003400714175489477071614218716181547277100751856147335361309982537662974089349209291445419752872422953421052411430431804820929532267113247049351732571278926914199646701464014372636447685144024791415042925488723163354011285519711124711308688528628172408923795059408716250970991691150615480934426296140034632181980243476345329600524638454707203381045385856277311603591962030818018454436307872905902159497098141569606692336783942922326079911393701182447717327674290354430482995539137561810831025)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1307903929471619868932932395404925636206716626560970219300413466567253342778556196918550179454,42269215117471162128214846781697668,4697656369089957537028034847740512517569995907307094460646185150267160823872313078116318039074204614651915909,573444380992426457156742535126383643752190944685786158714288678619670965534690572384510724320306470694534,4697656369089957537028034847755338428452195957524476643045356719763251161247291576850925036931856174315318919,571203542291081249073654124783185342633038428639873808639931360607432185581315015504134690148253423480456,492563560655906575085631334920728014982076739174187584760823726119823079859877379333650759995356934925902304822537865,4697656369089957537028034847703451812008477392509337772256841976759873599405266495088439146092671918596533898,573444380992426457156742535124573398506383941291107471468683762167798469064597946035730256166694600945291,4697656369089957537028034847703457239983570194696630594624265780628593075175580458388175946577085271906561676,573444380992426457156742535118240797716415221221538455724499519168219026995434329392371509378279469592205,69726994908579254037311294529197389059322009427542668947459514992826572936487842543601616179557412494,1110983119115099467690528682449239670161282955769636562974303982101034001268602180689280367998579383578255,1110983119115099470177266518462419230608823459087814569673364205710734818078111433010470381213771121143440,571203542291081249073654161832130438629322355510757493078500859921277045427916837936836258296946244038289,69726994908579254037311299051663307242693999037190534286552321067750042476744018225617889163179306642,74560025954015110123204862362014619266487881395083832414827539087887280284476680592214286837088965920857199324819,4697656369089957537028034847755338428120736884997067542077695193668162027224012203023746248973578289486605972,69726994908579254037311294529197389059322009427542668947459514992826572936487842543601616179557412502,69726994908579254037311292719062517273973929468174790102309321488307973313127374866871100748047953559,69726994908579254037311292719062517273973929468174790102309321488307973313127374866871100748047953560,571203542291081249073654124783185232205096879990853209683837564175024946363571460777949807547865842691737,69726994908579254037311299051663307242693999037190534286552321067750042476744018225617889163179306650,573444380992426457156742535120050932588200569301497823603344669361723545595057689860048239893710979051163,573444380992426457156742535123668883237158957163381422104397184320102036527141183855356876392020360408732,571203542291081249073654161838462818509481502326981340399296527124900598817322314764890139152693722197661,69726994908579254037311294528313911607039482961471430863057881695651483713761187983395850871690604190,1077386947982432407018904884253892345405867797868871160983615151842488279142545965379836222099848148659871,4697656369089957537028034847733094586853109010549644206527862170494692842435391610608385135433183164918509216,2662033695954489868301220858549184413835994620340509883321947269708702890447298600227219022726699419111864937165973921718073244626593,571203542291081249073654176658040989612949439118312016074498659401124336787782752157496532929965539307170,4697656369089957537028034847755324857299675706952978348606768268177708648591843076342073660705425668201098915,46359122283476397822369424556510633819512784159977331594112493885887887224047087888421975199757749810469223084564581263191717,37159860451947081091712515110776486,2024940593141358975822554329803793031497680156438617102661809261050430900558284938448196349627,69726994908584227391329349405073288872471034717991470094533511097790134763481103016573017209096482496,336451048447956987137387681542127745976111979177040336619570673025379794115224372188469509471227722842658928691892573901103935172,492563410275766920573445096352468908882290602513413122947777744144195910104911668987664243642943006269023875282087632,89959197652759541568290505565490574791258563861416791843725376908838238415538401962660593803385221013,397740284326324299370704793,736945747171406164527435821592498788689990152340437655771600321298116052441138739612618602628755635679224,42513168562388296929422340031819771,14675278820976185879895740936552206207837155327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1340904930482368195471408649917406363225745275978886787971999250577647429146224811352071800963682854457723014757942821166741780807327512796313030469467016364406766824480271594679312686826144872347710304093806291171287843408054363741558350898371155852957887655881397373056315373027157879537995367016304137959452797213847976929667791130280727166800679649261154961409989248380931217908553576563070659556960274314901813010110511432140865960892231836807522165091038651044262824070564676565921137076765072381999386560665966759792496322857194827813363315979862108523228628843768185701924953028560154106019084506811669774908095805101375889265578709895701077802208129121472204567345467844097355295970826492351061048185146335269006263874193569919664229718054558808602560286363618748736579219778309171985962181911101688054151154112094702745326331192075079770277618581715195292134626916446367089545402806597731676265421622977274182532591918411081497944663104106847382169187905453775477735320835824595005193818237114168587179518777281141066282388318475361981724767610454830063722488797269208015012130609822074281192350980345691328233364550084461158448778621475319158525998308726087749417723310466653947411308578923651584569708311028854386413750555445788761167789145413807256803200749926730444471320121811444535878600113462343459046334017849587496415799464097912340488662914934646020455025504110354270129505096053352122246175756720426698958161265314706633076318419457687085765720191663248103950228730097217098619019194445232295102530893606581777255038593209525090938640046673086509190811290240323158782869486017719383621294933552633471138501653864163771540037526281410675686181673607833697197381122754504771997691681039436604342039937373017357304189067658791163719997650384792204008577026170259746413463440131959407796662844724886114686547664873461723657197603788765472889787323728684664074974595021829820742361714510972530535738411963860635069973347627661350559640183499521947002854927922154847033602794997697357564172341816339005554227703388103549994734745618466642194146970366593499336124576545622369029842821581358095789485087508875698071952606829457063969781595137686194381647741456965638422826907557408422122076700004322209192052617445080579379207771276713565529214623170798591230308030251766126426500235586788825248991703409583244657143787233938742561600045563537102199438530094691653132930930902659313429753301591435057074107165306821151707222781906827845242463807057361203383129059710100302670014114733353572044976050002032394123265322891536015622180053869798064438448511589458963676346260778367399810784885516311056105489197268853846488814851875874015484173204711518548669295217761417159332462666514173791920366927016318909113092725213693481834009371697640470834971104333194514552172467137624077885748005586508530865893464492438580653979399278645604089749562212359176708357406181773699567408096716311582916640053512045393988909575341170197879016259820006493130173)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38332820835930419956952487764047401407429852334881940021770482655949622525690480688012087357774214310605820637271,82375425232059428189803475274203189298883527175158766156788078858426238839079954286269382404854994740744204431448,1340496505092971646313227526419475686783540120859625199310591713756923443574769584217484537972,4287252296636007280296248085984790354391271003932776038206790345450176155769866521786910756609917381677221156199975727224,402582038136814802204471419,38332820835930419956952487764047401407429852334881940021770482659969822594805702693645309636615390339482635055230,38944762048520955777485351886532735,1959755441898655414727706804701959091405248606503959844386848706557691608573952608906036916356,2776874275948733436689018589625110306500741,2384766726542408382343379440123674311710895619505131716669423778385424325683002761914891039941906210627559314332697676689744284725383,360820133009084643131700931854657041610490401759601605913876096102541951911432956214847527141468701247104693541321713106802552968,44045426392710527726037711408039189649718066621045117909408703137517131951765476171654948427680343560202682572401011731837065,69726994908579254037163059845711179891496037536253107560876780465291871260501901943462942213455065229,1110983119115099467690528741751072843247303581379500925894791838673859025731806945662215178478711791005841,60127369418428579171563122113338489861937423019283601726453579467389052540289000200552571072055217039562642665634,7339766774710519918403701429665622531951158291986692382120282143393344146911550506566565397975670273884663987,1039013190695334286051438150490987001232734842381487243356553885757230881132177431119431578010,17201464199093058415306137727840667,4697656369089957577769750963609005843219450452257119451692140986846797965943816132634136062751170014476349852,74556815046991010690598234679248092421033151261625856809333014438687120607722378645263125372797381194051131388318,60127369418428579171563121614497558205105355192384669288999539614692223738904522981904080410591003567340577206687,80118163882999447607358363544406874370393901010256955322636158426712598169049183019849227213284119324793726153120,4679299418448537592401426729009692554617901896347893069063779621444526677312618397117910992617190434829087137,30505982130226771147789420436631986,38332820835930419957033975669092122722837328517605600387139105770443070379523095740296882413411800650293952229828,38332820835932060461957542029617675180729870020180794710365736986727899928793171543582151841009770036280088965623,1512245822987717021863130438902690870391218198855831283407712292757368208835166361988853191470679431073365625470284345394383592722089884229153279]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 31477692008760457318016862622180425521534091628655602379847698689058365235010565103688614939912595935781724329321532318934310140304101596929236601858817292499138342392511524464559722649838031783575241994294042906329468038237047418096959476427770446763525915992267611710018018913745652314129571022783516563182406343098137281830119238720121382488572967228172782948822081641288176503912490293389773493967615425053129542045211745875429712047073979413283250195047652220288308702379175877536014430251903742997488856427101066363659912459908297818890646869036820888819169655876720717915317739312216589053286043356246862691245783908531965039550953463468600279221507756424140987777952740373026091534861434800221348264046440787279735464407503531686573664822210849415639095585367241910478695669489624551376682151307647078131859045561437830147033651957140432500032543631015790272179152540615515528903340572768348371316757830146892349272513652184289666615831732836503580826000072818209688762898279008953358952167001402889602299231106878368204333271892301834552436826085704759036513569023512346244750025159100536453530454545644402440011165779004223185709578993524918929286954153686903195496412925695822994097201036379878191315741770589505250626977654504794253411260536343344717160903377934041923065736309835761322530841318699375675100816338624436267702942315904668615046833785293703569464803699179066214234934147238532315101407673678102226094504063130837022319302651162176825853423465817116365563562560962788176188989613387940981630998771574013975643476016833555056220474786519726690696753971906523285809631786607991033856058361483274279898026676836086407585665742830786031098383973585093138336809915033902753028328946803264234060108112499094139517586936802515428286865762283956199984964615162449300272730209427702314262586797442194896593614958021562722104149885940330133091417668489148288270550741945632714200941109073958107572268612097943213300438059199628386073653944805873097018453002257793065096907747406048976865012042654055413578827841010768869587116159335996180591600960006777950563810711332533583070684050166293856935294736258149468308440736460265650446841543245734325663405916195738767729826729637227438389149799502460513223017325491294133219775241869574688001829275008872583835157648849877933448147017674126310765664352833117835002564216897068702286575555399794877694002524039842616699650808860611530411660871328022022029884841237103368714352155947568530206537023104947855906602838207253931043757002350197859929554056728173283785424905930260740071291080846500245636838595213865279431228058781338794481777185161106166713810603448007862124187703298007827492387753607331752215347358840664111547895104049458708640659448229667802067358591396112440427472221877113492516410231857440826454491692614033558726396656820813544889005497757152791387925215460530602790910993283507841817909367823899641695438128)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1110983119115099467690528793625928821564959131139302209786974556938812155938779635339212814023793869697673,30505982130226771129706851936809614,69726994908579254037311285481504678905980342310805281862738603686816757891162129342583168871532966591,571203542291081249072439786256065985671135539496985457138702585571671010096287467808462213647004550148800,38332820835930419956952487764047401407429852334881940021770482659969822594805704072928406564216804287414743970497,38332820835930419956952487764047401407429852334881940021770482659969822594805703910669129735003440895836733682370,4714342874379803979978128143043,38332820835930419956952487764047401407429852334881940021770482659969688768554447401996541485228474419444111749828,69726994908579254037163059845711179891495434885440663532149878226624559690877297179966153615602725573,38332820835930419956952487764047401407429852334881940021770482659604402583982579902848105356999648184857855636167,79967857157701922280773436786212356800641857327126822850959970583459018102667402941574635488141809856755959706312,9853441257835638295129159006004021563647714324069517237492337025808587842542373983677310431420387314349748937,9633265390700591430014520200055021217331244085109362249613528497227443246437879442102588650321815248440505034,9780049302123956006757612737354354781542224244416132241532734182948206310507542469819069837720863292380000971,9486481479277226853271427662755687653120263925802592257694322811506680182368216414386107462922767204501009100,571203542291081249072439786256065985671135539496985457138702585571671009609479920715250176272527066772174,38332820835930419956952487764047401407429852334881940021721445799836462972529164280071084369874193787713549873871,2572472060214820866354010355819121150604618549881674568968923029180582173663770651339989628833889576533428325087549960912,656327998529531474799479714155781114842266837076024978003035409864555774722137748141427488520053783708140775355298513,69726994908579254037163059845711179891495434885440663532149878226624478561237673647464843197422875346,38332820835930419956952487764047401407429852334881940021770482659969777993315306849422846663566895599113721721555,8511596058176178471333381328822165514098563828789143497576889431960976101406912408003900243817172,571203542291081249072439786256065985671135539496985457138702585571671009609479917086554165953189724140245,4679299418448537592401426729009692554617942339559304864880251581003128913379315472342883473422247332958810838,4679299418448537592401426729009692554617901896347893069048808729154918630887631473835553128233564549068993239,79516936981809346301018656511628804091385726277736425435735091938000352658619843258322520269697618536818356105944,4679299418448537592401426729009692554617942339559304864880251581003128912714944942611968415031255396218155737,38332820835930419956952487764047401407429852334881940021770482659969777993315305632399026565178845042759623095002,69726994908579254037163059845711179891495434885440663532149878226624316252440823092495551308710916827,314022468287942000287354779763076312329665350327352852657942059406473829410746817303617632849594827421443468346634972,8511596058176178471333381328822165514098563828789143497576889431960976101405584152338809130955485,2572472060214820866354010355819121150604618549881674568973861552064596415864495421704948311310412968009313495168084718302,38332820835930419956952487764047401407429852334881940021745962731315968383963664961344517523672744600763965223647,80118163882999447607358363544406874370393901010256955322636158426711706095682440373051872629495456024947400487648,38332820835930419956952487764047401407429852334881940021770482659604447196364672784228001262431573671804919722721,314022468287942000287354779763076312329665350327352852658343793947479631432619399448395786341839451645548683403047650,189559041062657358104030329171990982780065943734679341871363495998534885798191210345718417937842919411439866040325016100760826595,1191613929833500419270596456322258067140606899963718993230326485520681600817831450656817192008390235239140,38332820835930419956952487764047401407429852334881940021770482659604313359210421368380906995631085013055370801893,5366552050367644854878994617775069603686449303847319061780920027033230353811871941529769660955546659917244551798234133222,11585384211804479402005088160121826714120332035538799237200788431018652633996516294633937328507107995413898414045704419304096355017929447,656327998529531474799479714155781114842266837076024978003035409855576308528517756265832539359335027528721315274011368,254550511615861076758227135240970467843139519978675724355448418565525262319080247402523046978592633940919853155855671572115337961,2928111832669213247939110607528287653165867639670187103458815586257930520586552910469119243096766029863211982730333877262570756354794,91052823015151047530476738585099811498339776124758756809720278381245280932870573820199478635102581483,5376638963953921841557337818364158892787849929326796619800867082216446771455746602976582565619672776427317212157248123629,571203542291081249073654161838463149968554029736082308060822622214034622096696141943678097430578550911727,16054316580033785157449373481793439103094100840479222071475592434251882634145255594665926294254323,38483200975584932543839394768234690271896760816456263723276750397857437384746189755155491032338353139569546867444,199442161041416233356032004000496068057127093630799469034858632099164220009335248129110814,42269304273333688019813505215673126,13384332785132647569292361524603169809501597704609221552079909094683961080999826307297373652628412,7358117004477141835704670174805034419899495396775536896251677689031977307263098761953968325122270569139647475,7358117004477141835704670174723491458121300452227156022906469531547180511693501074068732340301671300910396405,4045166370565359600016005129482377215700911153801733591053710406152045017275078066578624911537268516729181776707345036287]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7310462892583602732067044415094601773561815164968603263649139819845952237379584554217126433466641594478794802716830873507082193633141788777920678097979899968839637480044243295876146135929952538789856349808614304160169498072688497492410219403385959867504941861609178195823245791382358633389984284986128265569990300853883876431159080477541645109627816762035980781513691408562592932918322627906374638073758159890998878836413815951216042625065422546383048066372029448756357160822942765521756856003872757583229154313918575223774149357104407390680475661289008022308581818371993425996997711891360153632033622826824021030257667441792703904503075855233535309179173743309955316208144829140171711577203690445667165645174653637626888001449676254411989524668851634474884947566303133294880959655209018895869860142200922144795111594445666095373860721456767010558194326354691357439685692313084912969551184056789336077972760029190990425238041074305419867627496160790458257978222619262310906771254042386042219777141665561110397640891676856070822490188781023673669466749657526799467023026654210398107538308372856259297934190337174099006073448211657011339622705920276325746923636693513259819914922362867299380263654828003160818629371489886289250050137526642457617690736831546032066155185256360018557812362744331424645916405292657136595158124465726174093674749979836010419149965557610196277638030124054280229496739175480619714973218470988339840580941761244506098603588670715416364494504671979660248662982134886282347962782507427072170416555107031905009303686199072470450604867753234126736216114676676053075538339755297124111190433854954786823846871244606599949342638503561985105588000112789519712697657785561033191440629457413435849811315545368557904453979868458014077422954141420312242273650457222539350478521427629901326827996388245833885370827457119417608304512660845786516681063592412548216658031273932169577550725774725167539843217294868361185182156088294457234518234680336475503600951772328322962776325949011381910196215663366546927315207859370253814060916376976402104596387690688663833732045132550372040860439049755394261704636057856369349341842882779142524354001014894440293586905888353393057122203192673215439954749334857306869278152263600708282473564542608038395841159973569943993287413703143860279348648869569183614542466942927215673428476735015130621140287894958804175863295831178314321792636444580349046180758177190842989635858876607153288037198265412000635490178584143577221208961479214557660259200194171613717149990464547979364636133918227214532398581155966679018692108052006000028469418416741858824176253745432151882810515969248464013949319733482919168650467291355768292337942505597919945888880596286680006116595126568924434273678470351511512638992143394024406884105822673952682395329584373542235183044252033931179801775743852336116545901344217563035529863745104011479609179445955344362755562342094209285856430902947992434306769017116107228397182908907389516390053213348083487713427928)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [285799435537612702230394084892914168996,1633829685685137642735883705550426141974951569547520019402195938463954350740690069907893761189,38332820835930419956952487764047401407429852334881940021770482655949622525690480688012087357774340433385619567782,314022468287942000287354779763076312329665350327352852658343793950472786785873088624876932879242399269804032982627496,2572472060214820866354010355819121150604618549881674568983734378369637607768533587451754497243912724375183489749183739053,330047522103732358644610223,611520041609449128736218905655030999107100716179944763691229174501239477256805052407648183551988468921551,4679299418448537592422316308464431576821243252824695923324069117363802359413269143159604784869318575163290852,74648442579278458097682989975667225233786377501867343971826285601091761386440641948573110600688841995,5009572180864607262607105275126013944685369066946107504158549397514208257488935928016537229668548050711328018,74648442579278458097682971881717651258191005393059663536526998833172256110887425817608292287083820308,330042799737249488999396631,74648442579278458097682971881717651258191005393059663536526998838489492612580747735950319077656999322,611520041609449128736219113166216592539948806604735051713862380473441385615787443145609351786822226785743,611520041609449128736219172451766282045840863473079376162071201347673534423756231347892363838344602432983,205805794426372757041975363073870347945387266458967253993901527375460161984873976050353987450640617813632141812279125178867625450653997970934,16318219083857885524792600301864817514630743587746834206388592362146211843095531870959620963828234686487526115112244845912329324231967117197694999893270643705382391557905752653045470180863]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1075316532641842861896234910418164622295810126129179880216393999894870727365751015193261330695700751117847051313776029397037348748244121221278376517182983808629945739305716916157800239296738410568651001415847987145899764371496605681787898336779012972968879505540707270522508001572011408337936385971504728559665725039047805818005610182262798775758679984022303371844527471915846032617207270203888219336467912459673699232087885015475766199917775455806076850869717986293554425108533264930298015272772254005320309117568777140884339753738831979368001384733257723574866685025516722507497971881774172880346387456650077641780287062317103230335911995287530565449793433540532607918482260869772527649863403072245318901363845874667241293867574510593080446634616657374969638045506721516457007073646493908850944738356951340871007427927276854058355751444666281041874579382722380639377749244703740025435944344431370063035579704017662708721617768676164527080448225838937708423795895006106417716606134671243002595798482042198345322293274278100706508691221715489323848267322363819829255034702850951488262123774159479952126201287082587390921234412518947542679450193864251209686027860656442337748928573243355754222622172330118158084415264571251245470012224240662239763440180665453494037237951413663856762367897935836591580841994822811801734266823085878615211483837852312954988326230173001130698775832268781270994697871140071701822190247143949415367786507893766675498703421093905123736501290516921798803310781833017905784908973995390279987247855493165477112752771997417113398050169180963165062149763248163331492282759946425804133715578377599949818528382673717758511009720531189507823459963210141876796389743600722969477228137746560249553004003531761018857655192101650911636035146402775021571249321433408301784395966445856485709502906435137972464924001168067501434017982471351945710275390304095290466225774618498188359437461366811649389029221776988970645872257009769384131208563686509941930169289597809604797764290325091179750420476711319934834716811599206101390000357214256059197261299150445023350206011148435196540543704234351360685095488694909686014378662767353709525486800186041194025782620488122491407747612995663240846670889825379482717467466450652531385140254597706189084654741689546466157856417358882536908536827420888068699580606895032362525093338606021919663315032878935626691930977860698733190733384249024127293909877709147277886516061315221602976308351583059927663879378297949347747685618492131628808027095477174810474438736371290526446762022481103899385433697848263659150468068132967312379421402626316329535638015511063071008281995000292164965305278831005011240871816209122757353548497574897070872010106178652698694279432779605064830582007850729435022976118430657939947280230866084319578613140940579138128910628814341382861236085172073521182025101121159645810416)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [64636571177354338969110908445807328267843867676188874482876316673244541391947968788347257753663723914111609845303,18724300374934922775279916673733716232079060795889140945354610896662300526191775890496665435518682,4679299418448537592401426729009692554617901896347893069063779621087594961450205520845435093547078737046124252,175401428183083482408301623105602656685133379581676,27436395176855531677370839293715817274029398961567552274881908738266209973914689385441699662964557517518441408618741639526149,7387815280415060154270841510026186832458262745965438868915103176963876,69726994908579254037407624498866635043376161297486017843241001656435197122379615900944546981451249475,4679299418448537592401426729009692556053546019611742858626372801013250537688085519865878376617373453328168824,4679299418448537592418834013751880926415475908578326935390492456250439675117774286461753047886320222225938297,571203542291081249074564676700479582342288082478048443631943127237367424174305009521522875350726341670778,4679299418448537592418834013751880926415475911870139519055034035698149021278645877728485880650371345340807035,571203542291081249072439786256065985846380129347136579422164648561187809776347900659036195502566485899132,69726994908579254037163059845711179912888199383195383230244708074322704798358312434340675679286310781,571203542291081249074564676708621765796950995157568678451136196914455900947395203358112721579962225768318,74559915866081542599772305043097311989371155427694217814039479410283591421941663225256451367788771616046285174655,571203542291081249074503983130745636928623907899654884475998677367944030438085524842938306002724755453824,38483200975584932143333668932842418579998293369501411470058566751557716162246690972431809295489415819454943704961,314022468287942000288522962867449106835010180796253003291236749413906509110018987323223942273831252691091402195580802,571203542291081249072439786256065985846380129347136579422164648555743291905642611521338737801767715714947,38332820835930419956952487764047401419190648992659397497867245985900548513634477225819074898468071907289475430276,4679299418448537592401426729009692556053546019611742858626372800968649047291024273582806940072076730316208005,2384668572621533549007985013471047783429465608259010431470283455369296991678359803131639359598183228978271173716433124128713781393286,571203542291081249074503983130745636928623907899654884475998677367944030438085524842938306002724755453831,571203542291081249074625385103361636375736212902770163069328011205217802920683639540460371694236301637512,172635677632756224305155739476570463690045830935711318055010609765857125963521583088851277446962989940787908620719046514996000649,314022468287942000287354779763076312329665350327352852657338991767226999168138560661408960100659462136594577659901834,69726994908579254037163059845711179912888199383195383230244708075652257312699305175906305512642295691,571203542291081249072439786256065985846380129347136579422164648544851597708181010858764942765224808789900,74556815046991010690598234680097898898260927184460979409952315437363745577640829234244284583660999662276259723149,571203542291081249072439786256065985846380129347136579422164648544851598681786189435616538325688835487630,4679299418448537592418834013751880926415475916805849771054339637693321845978703831298277283548435510596843408,4679299418448537592401426729009692556053546019611742858626372801013250537688085519865878376617377852448421777,4679299418448537592418834013751880926415475908578126068134960082465996929856231641136437772512097373121525650,4679299418448537592418835531461961119949767230613036346930596164501497355024047881876713405138241945107281811,291097237868839542903044598885093481903263273790124741867763467840830716071505585056800504890881517353390907924013634393615742868,4679299418448537592418336690530304287881940331680598892890743467672695970546829233386051940924769723041822613,571203542291081249074564698944321402150326648192786159997857355190943428399120742506028023268076909868950,172635677632759918544162022343397157211193216347880342894939847683728446436565324731753692870709169436051078052912473089385805719,4679299418448871348549796999000301934096368114270872882337376653417774807368493270829481158794183485448894408,571203542291081249074443408120350384283414804476646679310000009105953339861151439573223693466432499202046,69726994908579254037407641688190511852438756659645377898166008320018089731570387877777269259319228415]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 108715603898795488339666008274740736847707797783652076921974321221656095831757814600783454422447974510581372372831489823075359311825615762051091027413576306136527032103750321875090242895709152017057643592820699662345382937588969189092224741746862255277400490430066802629099743263749646685391819260206283350465638676567612332979987063857135667680039237872141382947565155457879572891942912764515648469735814792483442795471475893200058762463325865868434233878146198925479176877144064431665218679260602841332720100588292630400218465846589287197567006493330775953334451466593990350990035910873057968464293469146121591375203199947312383013047279093816934815265348366155559666493357247574112105557317344311209361925793632682715939216988860070419240297748980706187288933355965839839349949874783845326232340776253514794592808352052607201335384914635084862214935681133519590573529412377187841712954940413582129360010055755725066612955592154644083445151377329572901185161017673650790314725689730470552489565527365659062762962347849733370399933715619308870313143764424298945013879164321806035005353509155259897489561924704846079631698658397673503357836478339806680251415859995879683927394722505317243046930099631244878602156898903259666333289208127532933062847418194560924253835477846644642801870619754718102576182081433923600965826641933061078355963362568796860731057960156705398355076710174930709172028456804308023013245219256306556842330063021884757345494579031718430963577284697225172581191149768593277475880048228657039421681407512959618427484508105766901104715531492035047361617761168776996935341354467347715394748287410637063053505111597348466753797613003653429233574643287676502578555673588840208016794623218970100001134650899509907059661554127233157806358915613933311117773893016324513684027787568536576397510064754750618495926093811932884155768200378377995776873997007728749997069940479756936870376458461485536364919385134814235212610481113876726611169921276403209676601004151009749695840551612764865870735398813333265151551524039521672820935327577846024423594934583135767963306364793509613478004318469820115171522744082906000373309209976660426832310480956179162904510876170274198196760056514769500139093013088646503107818940032812383777388418114401420388538467885276135921218610649302805456228210771160687047408071832127445909064935741232665237338046029672252091138272272845278030820241787432575390302510088213803831155594377900842071006810361038208319324650194471047025397427878543744332017779112914638728519747347757226442221146830945670985539782949266734908830440556771938842860193583090119736498809924962214756199814720106739420421233235118948766267979381745188546215374585439309327042016299972993821754961357567799933628030585251373571795161995286298517408739218970577864538526644617258793159737144997443308229237853210823144694215063350833805706347791253196021818810029119544875210952439064303045512957912384978126285294506764028913066974368307149190876900114057342436788177484)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [74556833403941651943681071455681089905114630164693463464123767007651664167451920863441617736225711036888950880258,2991152096371856379651057465422,8511596058176178471363235412459306035568379064634523662505005085014062134219689795463824231479376,5295943655263705948130590344239064771715046623300883385024908977324542545396955562591873579695980635074179284596938618963,314022468287968877772809279649400544121303403171580074772566148453986414365797389676723113385596262319654887063926868,4679299418448537592401426729009692554617901896347893069063779621578331148505181419064052903667028532752660566,247185130998701046301199420803050166316048159424197940909211200989867103284438334526470234,34401353679209041055179220847966300,38944762048523317050809772762216541,69726994908579254037407624498866635043378772718933497667422897997303752121595781011600216559571810400,571203542291081249072439786256065985671135539496985457138702585571671009366011757963446295746304492550243,69726994908579254037163059845711179891495434885440663532149878226624316242537302778212509109517924452,38620193936155560154156672540391528,16588313339014012692884891875123419126962860041268263153863351539630162481855790382618786001959030,16588313339014012692884895850704562759789984071441701449918987333901187545289745253938018075654302,16588313339014012692884891875123419126963203338229080072560414416436276412146856169847343080913247,16588321489147818164248731008320216665193219435098053396999213973233474950551695620370592031684961,1113222863857277271901085976502362517406349307560506259508827000785960936725927825220632215274074679654897,22579956720829004853602687465806376340959221078671760338036934858743368985329746219222780747605024157858052520444813842385534909260347903]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 42115005166717645826908239110449601792399457667230886269132167423434681093680311935865706810221675266009431599619341843862240344006150314632273349841038353967568308599299782485748669824410241457396590336070893600548936855747834521600968910207536051318201629447710623140722133578669573023128946346524841978637054363996578792932884211459615148143420129180650824912893190879845756134567712888709639202151847670920958179905272591930785403265173612278538946969190686635005184676467763298672417102283968337638670006643744679087709638344547163036994177374794234385641319185976711674924113313261034686182304661547356001326771801232612113648620595155342046320625984811218186329009147302641738859447059290172692747756018847764989070721254729691393401167662313881924912362024905373061346655791040330941029091667387930042203381263787276942691695803829871026165511858912795411974883554492779961971233667984711785605473729586892610416738317141967482048901734685027725145778535402881074960558284836340874730518916413002587693039216522026839537165889494942625552149782581353356503885968183265690701292752664797997775231959090966241474595122277978662366508366855928814395995815743671652421461234083898373466160833503938500969236459970721347389209818349334168486886222483484871311243528280647431858488597749108639509425266557187308983881709840774123581028380142035797834817733882093605547183984201183959656281991828091343713975525551570992069863867530499486454512216005198960780734363874545790661352377621490747832482362551301843364148226001694839205340045644920726573122784424406994440789433136442172569929600750737653515092408303530867108327165407508259085980640276510641628526340223073841697101974330702474626796691856607116593179353249055250241605553124716473257494613649159436526065563122768808866359734838202866641224623708635884851152572167668235125294514983145172211611619312541869727846095729079189762740282908199439956052853531569555328598152327614638237443622205119440845610299303656201715591107717400819369355859347244613974394950574305430574565454804581896802811854775183472165488310566403831200721796789121742805793860014461852280567870421606126677717103553336946699366593114142799903973968917222809777730209228088090221801953645965418659764998165443447907725399394982142156948240144312204311801655841650795640431359384047933723990828857733695859104715067276876916637722374653461415814525573790561892805838789369009461234492600495538709774937714447973837936167638858683949426854736058594781945785513085270506947171797173617247973455425463047117860835925458801984754025021702742729130409983612054935986191647887185103480604663440590172378594856767258871066425728221307103833446697922095167577051164900921881113184738692955587806944481975258052448224525731154434669183319006503266875635550518419481954730560927667785747599021819773129761549871768819618610470904)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4679299418448537592401426729009692554617901896347893069063779621533729658106740889684053865707783878168656519,69726994908579254037422463980459616622964510916040476579962860771387833419806430297577361076740274826,140914395382511031741242093691549923979,319035490404374431751583754807422696076,591068576146892773116262132613279925596944147550988290989517250063893813396595203453391443278259917815766361903577741,72151925799181246718293717360019522167595721136595250364931304939439984351287773834286061636897472516764193372820,15577653234929713199536579652270745,14185327923602988850190492455804000986162898641781756381987865651915148094798787716586025598958327,571203542291081249074807762287355659038402045532583399325615558534160608847969456744406807109068692503321,2572472060215004350736997777682590912136889390485835509121572961902498487938626891331319456516242440841021781788187540251,38332820835930419957111399946761385953478877484673791960127026751851859326789674096876351694829382940232970779507,573444380992426462627723346449461815767126363046023489644586066783427397991791907191574743525998022736756,4697656369089957573698165748776046850021975484962921227227197827439878438704283112905242050162034296599198581,4697656369089957581848298947059630341664379767593021154793473226706812832118606766230339887203431254834920310,4679299418448904760017363253718767830178987074020752249248156503137574674940282598248034506672006407051656055,4697656369089957581848299250616481517993775402830365875070860908150861754472447359410490970120614749705190264,4697656369089957573698165748776040517310636246706074899721293638724828578978717336859717354367130979021208441,571203542291117919204555197372795270610387146281485812615884375460388475066225977844053392496890535328634,7780118508980613648632978616597392357488595148511838307234809965148128703532795944790363062673907000541297531,69726994908579254037311287291308212946789141250393663909388022993233163242351780365131335862254156668,69726994908581740775147300470868660487292459428400362969611632694049972751604101555144551053991721853,69726994908583730068092952282307470289292570185436206213251175943563525155503092193688452440573197182,8511596058176482028216224747974534873995675470924216558304956098119345421507096265313720335448959,573444380992426461633076873629884666303159782574621675187146184262566284863696374988551548010643857718144,573444380992426462627419789591949241459451300214054430961625097465486707896497804433031953741297855085441,573444380992426462627541221240811788634853567442236541694471435833973625943375845516609685273487486335874,69726994908581740775147314040254117985284110628125168675225834249126300756357699929080176981311601539,4697656369089957581848298947059624009284499601863583928255230564086852106416320364011993979366805822085643140,7890206442548137081190297533904669474214562538126439095294487568836991238550162902625832362868211811455449989,69726994908583730068092923333953701887716305191722292515179123492044079371534903541334172577462074246,69726994908583730068092953186822739514276697911485570499829023639996062612265272567068227114813733768,4679299418448704474562615617184301247260351915273434220070837045302284402698804932623578934901953230515846025,69726994908581740775147284187385080358723717908361890690575934101174317515627330903346122443959942026,573444380992426459643480371138657363619959998625951757782692061400876173567677242810875456079450911914891,69726994908579254037370572840997840166834137332609316028884515098426250080014137800308901899495652236,573444380992426459643480371138660234746440263500487330641130768643464393229009665691682403689528012422029,69726994908579254037370589124481298967414751114756584397244595818257626447116753299941815994661583758,4679299418448704474562614767377824019484429080150833600769838368677314484248215951464368071283485005387512719,4697656369089957557399391200375308100963332147757488391522407333220874213790434129956731499613327843207003024,314022468287942000287354779763076312329665350327352852657942059406480040837345076328277234954746940056750182763707281,314022468287942000288256025599038283109293391025803190376175916909530184879530524654635035581352528082633156045421466,307606752967838851392222751110707227223207239208145309048299664247573731982237,19535204946915602722502585022391085015593223427069766921882745349058182257585007768055876667432407571614133371016147774576018991458925519,69726994908579254037363160336599505624333510039242681686625345981658571499703933218825125864503622608,8511596058176178471364140038156472568345125712954904036785112746156972212580607084871636001864657,314022468287942000288256033747182188447237734663941820749838771552810579751544203540228982812011606444372523655216109,173312929573668208536188136963781099953525731417153719011150046441837507737283621693015453468632774425213041981057527952831527935]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4795171029863310696549024558716884175904747536528109257881840204079023664885740397160010526096680516181604984697458446272262682342671550404680255863244072462182188500215563790035486724853752175785438162784474867717105533944592853162456690113954250304712838555701574151954216497836717700146641317117884073868775301791189931182808856578453876395860674395691763051315724785232627571975835107441718723866761530296736648585347180033326643364279896941958879149491906712744953100587401514095496510267584595544939199664747148563886564526020618551068124467640854996855027228741628456092616523408561366733613379715838641661127187122613252824172206603074881789835231292867994134566332233725166101057948451045119321408049329666452181206865582324392293047622058300016941966163438861596892111215450577817031969422866094298979362563290697308010602953887310398354046804563797628011217576531902145834358478822093125976091337256000798133330144459919398100424537581046428817992755459012919254514043023900327547708178359184085686972312236357476961521469891266110974312903736184839927035367199523607617006028651237918017306980743811756176396478197364301753476724122544894517395315010269022921076422891777117760590090394991788996879783973892961447060879650807023174498215321432575976530960274976558202872648271933692709323748135543726949128118957214624866946460591722517495345597146548623520550449655485662290603407032083063534852374355002217576192708533330327297630362212191578894186209345321077960928560738837969945584065959685446979423881405601359965542216842684068891448831681602452656931282645005796704244574659504966544135115631665429894230017916095204707240462956427608975607814767940697531499913585819915729485635827414798146077054268312218751973390240712362134208622846511765507769975139677326458688037566791299904671787128959633017115024807658656519635515460902309074414072913569455473067443233779103537125145356091971419971646221227784592238872736770543038332815688003609002991090592313840630608263239061154906535762454770616728582672143263648951214940949071927676347400719107058028812227762824049198436510158872677810544387536708291696493908107138826303940061876921535334291349037033680528178266381441456114521683956167743476074916493087904767430418804553613011380307788423002233353554423627506378519282023993966619416084778646502021490830883450719277492316569980282999287714082693105628010589993612621171864235175646882554009404861116062371021904472718792273045140894056370961696792201179228322978127258151074892096995204143918552864933489268146974078173955014276337964848568513507167886585407410172258066343356312666621179437242281963513498732280882868458684450593510018461758899006072461574938602145110122210812107585285363744726680672705222061357040254202169765826543620719712938037571950845191601225025536558868286868371406138084955026831813088782196422144626116040889028625097069751774896971343419278445234397742608960362261766100457274600850378808469268854300906782654597168)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3723874771756197647669024046098,8511596058176178471357807658276306838907899174712241416824383054401681076764162124306668333415626,4679299418448537592401426729009692556053546019611742858626372801013250537688085519865878671927421413405867212,4697656369089957581848298947059601393310611366016755817782598711716063321711823826573972906167157763914972365,324943303470900271920953023203803797389050351208376318429334146066349645995376686338075411684994824542286296082666849597657300186,172635677632756224305155739474656018551358201274516739346495758883822472882857272037271783329122638649319609306830383518253694174,315254382391991765758694278346659790896673467741436161905294517228158493371201233970227490511412610482016992727514336,4697656369089957573695679010791792655368609472663865519019662330817321720947876798614089748804486739194395882,8511596058176906987036398242798767483394715848594180154050314339695425106176000021417001256762621,2582563900555196531656207428032685980001203171616089598167405146370317899873192934417368608158944083795588122517275000098,39665930599475130757981281516099846835415721972592976027787784995633869918436578628327484448725924604614957432380404187381035,20988882395506816604472833832120542064658738069247836294150289203553510482835484915587594539698471771349801821475801548909324493427686705,571203542291081249074139732713454306646705253028735516908621947686307840655475816860130524360671748013365,464243218322108388639619393667580997542503108132505925496787602151429879443057209914238103237833523037695200760806711,30831362340930524570515877785943352,172635677632756224305155672276571685990499685372801381643492274555356006447146733119009298951535410571997959527110525247211814215,285804709538512620672153285104282058058,2297891169773721772634578992459,571203542291101620430006685470925452169397819288998795213581027928275329915378335746280389987661749796172,72302214167528130624942189527458685664845915825876126909486320706530864186762189562536370291513847589150897847629,4753998062509238272672796785999,656327998529531474799479714155781114842266837076024978003035532497124484566584962861900776520614874679863747423616338,21073691117280263494160403118090473292381984432293582524229271319419052154474498302395032805626542555739567000970893977566547,2572472060214820866354010355819121150604618549881674568973861552064602410944568624882921241136092656334946724797743218004,70000534789114557636848617997955766715200920210074678178353309103552496934658939592082911345257758037,4697656369089957528873426651088686614753234131663936803326293970523099767002451081228406517377959623150910806,4679299418448537592415352568942166427661677225720263879006585000639023451409166602427419664371465635357637977,69726994908579254037311285480621187968783750237958789503907081028526822875707820726006831614557011413,315254382391991764118189387370885897166381901984005671404387466858361046779619607754843291574015601276519845642485206,314022468287942000288289408545613888386388381616946883316237637047712340029421524285502770016394380428945893691080155,38332820835931787055616944153127136033168319991579296556463157493101320717259428898490111776470079534992420093412,129688130735376155150772662860382506677775188448668491943179803981406268301416155878879922326834894984281128958364112819075787792109782853335072244840178312910458540358399177113087]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 635889432766421761466703734320953532812424592510399841510265070322791303717959701781346832624293594060384554020023490117807175915263659633028419685953192587407190553564814491423942570988124895143256077503270114376635349591371718226391354152363716673744372946174222442407824195141156171850708162141858921866853155084592582491740398725065618139908393828168040407522416564609100583070841268530640417271854664542339563993875796629704899403703711660741410891650923770495542913777117333293584597699065603845527451502547325263657006606534409980297997246237203837109664318893984406673735746724877234838190596438057626550256236440888557589584633907221477494323360719148929568873791529934608228224195249280342442177196348122021268628638094128498868762673888450239769323133583364323628627961498350933061838323746264557867896039558271573074629655577744118828092560495456803394413273198451396370528911834276065084417269865017643686487559286373809114518972160308252669320402382105799094418691350982973058676267535122559707343907723181956909276983364690767161974811622221364478910629005311769865910174700843970432204699565225712619153756156956806751041364503247622688138792117037796611830836063357614890665132085122171888490744489019814007540018650576031622194194743453459240951400720649054076195686242015885787329790452072751557679652377009390248902407695309366819266082209142774677128066858729747546993153218254882270688503415440488483557225364276442676099150999149490023092390462457702706784726880104172886293216889494820771713794897737397057010060335743637516653877662258239229738269110353780233639711067067322005950579144125307763431297846541587508576588656422471527700432232767267504460456942234505435569249289491418250471006788279009525004499255730952436604793295944814634721856439535641312040433196710029787891386295025587795230696035468380737021159696938329330662290189909034915498610543178400814572784148850161734888539272802872534025616771172235104291523141648968638421969193218938594273862184653429291213900427437486170712362460744411307625230498978532447803570301575509246299811057946562093350757108444132015864100045250271960258978598544835300591913835870489381088829639511345972208763765806101020294101886786773651900320733459751249297562941444175582231606292430645768746865427301360693394909943799003041220924014383765641497792176348313379587650737501300204328229058640401333056459859463895746770602402084388438404456012709619939606732159825324780522158830372729736376772612284524330150365830707805428424659939772807333716350823535143047574113267822303758836502508786055466950552846829847717270836465171197789894062774942084502964636013897663596938902184585103068862319457470277839859274520869911941322577116965744088490437967633904358768577303310772099101709179446393216991570056833473236677832503529137260757067794586218929606734469384588272750034246216132313515555878471389106101573832623778160356099206866218052837880116102127059816729176595041586973762453111265845416217423201876505)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [126832664879801548590263446104856811673917827439146392011298081740548330494031548809068534]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 503 s23 15872 (Replay.Compact.unpack 503 15872 47350211397532837783885227437240229202862471906929336008188727326987395282986042905771198326875196844620179658607951025891544794424712889743326832859922305098292246891444050713746679503761492111189007219795156176004694079653865740452285812355507636263522872435322963763981017706863603011175980956538982172865107522533976414536058030365991660254286289295993665866182914058521522239758848694275781726512166650288025570122973950451168952139235153802763157690881990144474247176269290686045059067233466466154029539153458683821721612068980472923043541512108704571238318855236179698040050232214189404205032667799314313493089770312505765547582702063815673904279269263038560399474975035966764916384532046804042038554645274723436206452557796535336309979554883998840380161287634880701389023411429267757188658359465457614047269756190873046953475433954383740255028466306693510563455658632664640442068557036572077021553679448084720664442878021521049120286514064871822855129925618462119746014272651731401996248865884367220844670401622827339337611725356355288943493657169638986623792162537929228914594797813120778764211759699297941740181956667557758196379533922180176084372314666947818451075786059186348405619223554949167885329400248448005496635014556933732640703891766480394944129618030705167045727708410874918524204692204303452766953232171355509598405448786257555783862921423988369668293397545883442134768740037881445715076805233096135025597684571563583082677117013401101136715724893563446704446604661042760505789490381740816630738532557562412083664470556603837404588492534239205151158406194819179390882978168037238319837392158016064779329384685941981880821708798278161714483489116582189669917820339168051084038654473105420348170087688013421076035335765391928161773452945373577564652308209719519799253617111133314348799539312968729129012994802629921175880584433619333767310329137747675279856353707701841750149649717808529226318380634483897809809820554380827309473090361010830586610492700782202238698568408629750308149309876440803123147983459995046474920663592121481548801108325244935502864755197710338529183648113903684781618585353017491123605236219670892158371084585874141058750383157017886639575225708792548754598755325980214893090594022424503456434807570509418418347152329311290106959953180439106785573102792125881057278999715195228893193721552558067522995808081939515838321386884018483975948232177595045891986735651439655535607934271847686995559364609164420465449250208488586484744742300980267774852061953738843630701344093003193742760847002831505611544335838047556323478342032237831363724114487441156088584617527491837718879002094379615465281688506953472618197149555571026114111885043057517123377075430118050113826882440625819234647462280123659654320381326292807032918053272921098985137)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081371053252258937662301671383326080756160415836009117207875054945435656 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16374
  rw [show get s24 16374 = 61518081371053252258937662301671383326080756160415836009117207875054945435656 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081371053252258937662301671383326080756160415836009117207875054945435656)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081371053252258937662301671383326080756160415836009117207875054945435656 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081371053252258937662301671383326080756160415836009117207875054945435656 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=32 ∨ z.val=45 ∨ z.val=53 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b16,b22,b26,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = true := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b16 b22 b26 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b112 b113 b120 b125 b127
