import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 4210959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 79720028971023) (leaf 79716807745545))) (.fork (.fork (leaf 79720028971017) (leaf 79720029102097)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))) (.fork (.fork (leaf 4227349) (leaf 4342037)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4292893))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53328528777233)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 4210983) (leaf 4260135)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 57727112241161)) (.fork (leaf 57727649128457) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) (.fork (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (.fork (leaf 95110776053797) (leaf 95115071037483)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 61027123585063) (leaf 96210421866511))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4309295) (leaf 4358447)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 757673105447744466510940487698)) (.fork (leaf 4325683) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 100609005248535) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (.fork (leaf 31339772813353) (leaf 66524279136309)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 69823350956091) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 4227397) (leaf 47834057990151)))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4260167)) (.fork (leaf 4391239) (.fork (leaf 817101480593356629586108497930) (leaf 4342091)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62128917192721) (.fork (leaf 831958574674831012416107118608) (leaf 70926084087889))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4260177)) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 4391251) (leaf 64327672045589)) (.fork (leaf 117105840857173) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (leaf 66528305946709))) (.fork (.fork (leaf 4227413) (leaf 4391253)) (.fork (leaf 65427317907479) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865689) (leaf 66526963769369)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 53332555817045)))) (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825498701855)))) (.fork (.fork (leaf 70927023611999) (leaf 70925010329693)) (.fork (leaf 53332555800657) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (leaf 65428391780451))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642281) (.fork (leaf 67627280851043) (leaf 59930565173323)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 901291679798411096616602468428)) (.fork (leaf 4243821) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324303)) (.fork (leaf 69826438324271) (.fork (leaf 70927023743087) (leaf 62129856946257)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555315))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 63228563054643) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 64329148440629)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 70926889590901)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 70927023808631) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997233119347)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 68727732084829))) (.fork (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 69826975227999) (leaf 69826975227967)))) (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841401)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 107211310260227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4473223) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 114912455172233) (leaf 85221614641283)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 88520417976337)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064831194602836918288) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4522389) (leaf 118209782145159)) (.fork (leaf 102814874558491) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 4538785)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 1044890912811712427400822308902)))) (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 106114751766673)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945587) (leaf 102816619585587)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 121, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 4407735)))) (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 1089462195056333739222426124344))))) (.fork (.fork (.fork (leaf 4473273) (leaf 105015911211163)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691421857))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744801)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (leaf 128107132035209))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 129207314800843) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 131405532717199)) (.fork (leaf 131405532684431) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 120410953392339) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 119311441764563) (leaf 4538835)) (.fork (leaf 121510330785989) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440)))) (.fork (.fork (leaf 4473305) (leaf 122610379350171)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 121510733455565) (leaf 139103053766869))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 122610245099727) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 132506789404873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 136905372803273)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 131407411962027)))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (leaf 132507191861423) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 135805995344051)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 1242968575382764907675556429942)) (.fork (leaf 4407799) (.fork (leaf 141303956283609) (leaf 136905641238745)))) (.fork (.fork (leaf 136905641107641) (leaf 4497955)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 1267728283084220674326203465856)) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4424193) (leaf 4456961))))) (.fork (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4588033) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 4 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 96216998600721)))) (.fork (.fork (leaf 137998441078801) (leaf 99517546799151)) (.fork (leaf 138000991215671) (.fork (leaf 1204235) (leaf 10200743947)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 1138723)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 548875) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 16 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13690830883) (leaf 13691543628)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 138550679928886)))) (.fork (.fork (leaf 12885450816) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (leaf 131954818023496)) (.fork (leaf 138551887888456) (.fork (leaf 113263388508236) (leaf 116561923440716)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 131955220676686)))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 138554572243056) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2891787) (leaf 3022859)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3514507))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 2302099) (leaf 2433171)))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3121299)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3776659) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 21543190552))))) (.fork (.fork (.fork (leaf 22482714648) (leaf 23690674200)) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392)))) (.fork (.fork (leaf 25703940120) (leaf 26911899672)) (.fork (leaf 28790947864) (.fork (leaf 28925165592) (leaf 29327818776)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩,⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 21 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462036504) (leaf 30133125144)) (.fork (leaf 30669996056) (leaf 30938431512))) (.fork (.fork (leaf 31072649240) (leaf 31609520152)) (.fork (leaf 33354350616) (.fork (leaf 34159656984) (leaf 2301987))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 42 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18859065396)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 23690903604) (leaf 24764645428))) (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 18859081782) (.fork (leaf 19932823606) (leaf 23690919990)))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (.fork (leaf 29328064566) (leaf 30938677302)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20335558720)))) (.fork (.fork (leaf 21543518272) (leaf 22483042368)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))))) (.fork (.fork (.fork (leaf 25704267840) (leaf 26912227392)) (.fork (leaf 28925493312) (.fork (leaf 30133452864) (leaf 30938759232)))) (.fork (.fork (leaf 33354678336) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2744387))) (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3088451))))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3792963) (.fork (leaf 3858499) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 4169795)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 21543583816))))) (.fork (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25301680200) (.fork (leaf 26912292936) (leaf 28925558856)))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 18859262028)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 38 1 (by decide)),⟨(endpointC h 32 0 42 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933003852) (leaf 20872527948)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 28925591628))))) (.fork (.fork (.fork (leaf 29328244812) (leaf 30133551180)) (.fork (leaf 30670422092) (.fork (leaf 33354776652) (leaf 34160083020)))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 62 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 35 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 33354793038)))) (.fork (.fork (leaf 34160099406) (leaf 18859327572)) (.fork (leaf 19933069396) (.fork (leaf 20335722580) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 26912391252)))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 19933085782)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040)))) (.fork (.fork (leaf 30939152496) (leaf 31476023408)) (.fork (leaf 33355071600) (.fork (leaf 34160377968) (leaf 18859655292)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22483533948)))) (.fork (.fork (leaf 22886187132) (leaf 23691493500)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 668530540958528860065840054278) (.fork (leaf 668530539777937239348428750854) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 79720028971023) (leaf 79716807745545))) (.fork (.fork (leaf 79720028971017) (leaf 79720029102097)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 64327134912533)))) (.fork (.fork (leaf 4227349) (leaf 4342037)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4292893))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 4210983) (leaf 4260135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 57727112241161)) (.fork (leaf 57727649128457) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) (.fork (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (.fork (leaf 95110776053797) (leaf 95115071037483)))))) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 61027123585063) (leaf 96210421866511))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4309295) (leaf 4358447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 757673105447744466510940487698)) (.fork (leaf 4325683) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 100609005248535) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (.fork (leaf 31339772813353) (leaf 66524279136309)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 69823350956091) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 4227397) (leaf 47834057990151)))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4260167)) (.fork (leaf 4391239) (.fork (leaf 817101480593356629586108497930) (leaf 4342091)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 4211023)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62128917192721) (.fork (leaf 831958574674831012416107118608) (leaf 70926084087889))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4260177)) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 4391251) (leaf 64327672045589)) (.fork (leaf 117105840857173) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))))))) (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (leaf 66528305946709))) (.fork (.fork (leaf 4227413) (leaf 4391253)) (.fork (leaf 65427317907479) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865689) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 53332555817045)))) (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825498701855)))) (.fork (.fork (leaf 70927023611999) (leaf 70925010329693)) (.fork (leaf 53332555800657) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (leaf 65428391780451))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642281) (.fork (leaf 67627280851043) (leaf 59930565173323)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 901291679798411096616602468428)) (.fork (leaf 4243821) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324303)) (.fork (leaf 69826438324271) (.fork (leaf 70927023743087) (leaf 62129856946257)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555315))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 63228563054643) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 64329148440629)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 70926889590901)) (.fork (leaf 4243829) (.fork (leaf 69827109511283) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 70927023808631) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 68727732084829))) (.fork (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 69826975227999) (leaf 69826975227967)))) (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841401)))))) (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 107211310260227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4473223) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 114912455172233) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 88520417992721) (leaf 88520417976337)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064831194602836918288) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4522389) (leaf 118209782145159)) (.fork (leaf 102814874558491) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))))) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 4538785)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 1044890912811712427400822308902)))) (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318390276241) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945587) (leaf 102816619585587)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 4407735)))) (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 1089462195056333739222426124344))))) (.fork (.fork (.fork (leaf 4473273) (leaf 105015911211163)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691421857))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744801)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837))))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 128106595147973) (leaf 110514274869385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (leaf 128107132035209))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 129207314800843) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 131405532717199)) (.fork (leaf 131405532684431) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 120410953392339) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 119311441764563) (leaf 4538835)) (.fork (leaf 121510330785989) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))))) (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440)))) (.fork (.fork (leaf 4473305) (leaf 122610379350171)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 121510733455565) (leaf 139103053766869))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 122610245099727) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 136905372803273)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 131407411962027)))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (leaf 132507191861423) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 135805995344051)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))))) (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 1242968575382764907675556429942)) (.fork (leaf 4407799) (.fork (leaf 141303956283609) (leaf 136905641238745)))) (.fork (.fork (leaf 136905641107641) (leaf 4497955)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163835))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 1267728283084220674326203465856)) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4424193) (leaf 4456961))))) (.fork (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4588033) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1138699)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 96216998600721)))) (.fork (.fork (leaf 137998441078801) (leaf 99517546799151)) (.fork (leaf 138000991215671) (.fork (leaf 1204235) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 1138723)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 548875) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 13422977096) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13690830883) (leaf 13691543628)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 138550679928886)))) (.fork (.fork (leaf 12885450816) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (leaf 131954818023496)) (.fork (leaf 138551887888456) (.fork (leaf 113263388508236) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 131955220676686)))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 138554572243056) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2891787) (leaf 3022859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3514507))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 2302099) (leaf 2433171)))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3121299)))))) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3776659) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 21543190552))))) (.fork (.fork (.fork (leaf 22482714648) (leaf 23690674200)) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392)))) (.fork (.fork (leaf 25703940120) (leaf 26911899672)) (.fork (leaf 28790947864) (.fork (leaf 28925165592) (leaf 29327818776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462036504) (leaf 30133125144)) (.fork (leaf 30669996056) (leaf 30938431512))) (.fork (.fork (leaf 31072649240) (leaf 31609520152)) (.fork (leaf 33354350616) (.fork (leaf 34159656984) (leaf 2301987))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027)))))) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18859065396))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 23690903604) (leaf 24764645428))) (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 18859081782) (.fork (leaf 19932823606) (leaf 23690919990)))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (.fork (leaf 29328064566) (leaf 30938677302)))))) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20335558720)))) (.fork (.fork (leaf 21543518272) (leaf 22483042368)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))))) (.fork (.fork (.fork (leaf 25704267840) (leaf 26912227392)) (.fork (leaf 28925493312) (.fork (leaf 30133452864) (leaf 30938759232)))) (.fork (.fork (leaf 33354678336) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2744387))) (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3088451))))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939)))))) (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3792963) (.fork (leaf 3858499) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 4169795)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 21543583816))))) (.fork (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 25301680200) (.fork (leaf 26912292936) (leaf 28925558856)))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 18859262028)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19933003852) (leaf 20872527948)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 28925591628))))) (.fork (.fork (.fork (leaf 29328244812) (leaf 30133551180)) (.fork (leaf 30670422092) (.fork (leaf 33354776652) (leaf 34160083020)))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 24764858446)))))) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 33354793038)))) (.fork (.fork (leaf 34160099406) (leaf 18859327572)) (.fork (leaf 19933069396) (.fork (leaf 20335722580) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 26912391252)))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 19933085782))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 26912620656) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040)))) (.fork (.fork (leaf 30939152496) (leaf 31476023408)) (.fork (leaf 33355071600) (.fork (leaf 34160377968) (leaf 18859655292)))))) (.fork (.fork (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22483533948)))) (.fork (.fork (leaf 22886187132) (leaf 23691493500)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,290172600616895098206425090,43893531317140859200334999466348548,29856974738307892275596510602104838,1862084285640941804983915515915,29856945013238511299420266272559120,249914984625692740376979467474434691089,2416720113589386319141960028180,244597423605448176702958263867608043546,244597423605448176703030374238472605723,38133366582021425159386365506031650,3644649027684030516660369002538,186104251986542214890497141950568992811,305741587804228498985678562294759821356,186104251986539797038821883895200616493,204715715923834479875035254791665913904,22717804197570936019325552790081588,2795589178279578608743152335584827031729545696354209435704,42512821916204311943080085215842361,252573765106100831984798803976665862204,4536095224758256227553485590589,32886730854116157514563312765433374896712696565825,329669314529127012267222960764056244291,249914984625695158228618696732784169034,233962301564917945434038904101108486221,204715716399240931661029344854877540435,13738239170499473369203402596375472641592135764,43567269502090665129625028923592790,20771485298711682736296312020930750,196739373710084838569004015051107209407,3169205089899514502266808701120,140940972225,145237708994,110339657924,3644650234838908657026756776133,35421207669742643482823,41216362200273177183272971102195914,337644682622678749505226878858565652684,35569088025425112076494,233962301564954217193286210091148644559,42269670743487100654289191162679505,233350872963422064103657682,149531234515,129667010772,146314006741,139865002198,212692057483959033993285391561339703511,212692057414605377573633345066795798744,140938744025,3347527697054309484932488564954,129667797212,3644632100508856551023087980767,30506011848043778176203174583111906,233962301564917945434128989302559871206,249914984615784383621548223609961156854,19797543375052570856361804223353083,249914984615784381850534671952799076605,212692057929625910616795628322530791687,329668097554835392535778668967513035017,6154882267793533346930356730734165266135311712500276597004,35537218114064400260445069748408589,162180745131974368052331511499049046290,1001911597385824040429772294869718268285204,3169281252668872079474821173525,20771574467875786934626448950464797,15253996386682796349179506987929889,25962752021863400093065534578921762,31584104798008381247781,2416750340277336151345822830886,249914984595977343288003923809345999143,212692057335377215059369014069516308777,32027421276070736040234,15239654588789769631834542267994405243661984456848773726143054533737340722343980405085,19229546761166655046053559698624863,408123901838427410450702365804367004885924877023000289187528446307,28485105911594472903012,1644360053834124851057981014944967000494437,6081445212894939188725347395680684014691393785976593715561,15057344066659506058239778431740601619267065148913734675656066243173224604996607250870,186104252075675106644611919399380095416,20528096378630978767029340225409480,35537218124943994551041024373494219,162181475219470175152569332468890636755,124842218348516797905419644295272167761659822891871923867882949187453681375632182210564603,164836198792069890709839745405337473532,1350338140504636544695007194356126500688383]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1014599378789990209665150362654760400792181920577169763791396255669249984105806693636195665434358945709374738656841306660934335305585967604278972925843017912803999692683184557955740311490840760484959386477672942167252948071340440865137594609818951707895399440519323878534819217652522162310023144875130853353914791317952422764170825833559204485530801380444678403627903810654890365476464037426109021630725117106854333863932238155631646242219520015790191945310984629043485604182847107475728560892031882461684841361406865839738185285839495985798057173876957697950021397472097817092624052314366302443366921112048063859910161612880336349871723157929240391846301708267022851937854696364155048359559260471084788377260934600452609628203184511351373214205282084582375582251909503962816727669272565779353695094282135193627494737682289837270880860054408813979540460260202055806560210932756535876952006140843235599289629112608105319491934170193552421370078088743592481597066422227300571689242661060490470874516128601303948512575738612977016185723835392877724982770205029308190688535668607320880555174364450757061253294821383554781065701992697730701010112979806517788114143995551631587313646323540972384696140917694127123307909444103265721304842368291404291147522443579589582458053363192448157625519658291410943574866784021040880087633698279313516747415525859987231783232893938224684210216394191731438264793129489512765611151047355732764190583619638192599071960736575020740748208946317937358065683945326409314937622937507619027530507546275297994287732120882062033927466977949805331372098175471227220146980403184031285387548002429749379803916263956662188758185680117835143980577743118448664977139416840400974572370223868652027021601615995902964807756432562146604430801457290356709508242922026667871246391344501645024577642608454882697263603247143838934955582535414650353002201149250450369631725727225703943160197698353555186644979641616269778560559531391156116168068050808803886633668169862353830981764806347290152902626326982296683969707407475301499257657352707449106748386083888099983832410159565393800991882494871083604153762409568927656522107446665086825571278745720066600612414548910519947492065408008328123179805636166296398390169417274121056109214221985772898939863211262436649113601058809329194325452874390968966139430743226614017700741469338037377038473327702880880373129753602600677946036953214243846027759140428178431114380240455422317775439564234901361079491603135116536103970756809739671287464020526302362331820388182950247818604596265925011506204129178296674635165435675762613292243681526894726432192639413439466550676600102804767510676285516977832925032895469575654293830537800919261308280667979766946928632755392290258103824543133497370540777385153715331984782029480198297021177785912507940152616303219307982412741658746938331767865069548586546208864320256514228806933675582123097596733096760378576111265850867039175509380507739533773058571861503052661103151178726011129745760828321773280523584796772803059540641315778820349468329270574961353489660811698440955851631908072328347640891352969110231437658864595969122090948681711915451835136610799987410858513658289998)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [196739374185455023761037313553412002330,297767842154864438560189097180766671437,24016036828635119678110564402598479,24015571433298488652639064568369748,196735561181581219780415100482062914160,209004190203027195483829063202642501465242642108880671530757198484,186104252075671479867369263687937561237,43162096766047774152942870219264662,24989711368122979023220606944547480,186104251986539797038821883895201075865,751328401830199965595201289394025873053751355124290324,43242750948432238402841872903017239,253903155380969617994779996593158066969,29858083935000943687662457752916913,285803329997958015855437189731939980211,3208861485626584720714412200884,918363976761232659249171365790173362311465420761862763285216184271784127970655434977741941378877373911989,904925508308141383088180087055733604047570921502955822771709262556483343421038470996520688208644594045878,864610102948867574003058829962746552917315922201794230963155885417983881938764893670398466410078334456759,8550725082513084491706955132120825333660481033166047719203877193950470319761076959999925836272073807459619768,3723878398533908730527130325947,289791500574972739693747890257252717500,285803329829594543882776625237187826621,329669314529127012267078777397937968062,297767842154862020708585894520412967872,29856945013238511299349896722158529,212690516010896621932307325074059301828,25962722349988821341376621411570631,169927248626021776299585706706428545599965942192657332486034549441631114039153167376968570286878557102732554748834559331022246857,138792768458,1644360053834124907879560590187592115753931,2911758290802637286683556647884,2341300877963929563555027474510490168103885,289791500535351403257753963260164871119,25962752089568706389893164498195409,2532113323003378157311464945969970411912903930291552278067054051359074271199386164796199207523508912988374949772191175635,4912455596463784758257670165461,25962682735907564155164629111149527,37321971159045143031472553543996377,25962722379007763540733579691561947,309093158809731989620489805886692746174970806777220650089530025740107426883764504706094912580654460520853221633266653,2341300881777161219535163002771723456517086,149533594591,244597423595537402833829644264231375840,25962752089563983807211123655054306,4952060006904763897976056320995,102051551864002769401916959132912459337799736122996123102876651,41657524977320113908159717963498964063937754141679,253903155380969617994779996591278756848,42594189297145527381072347183256562,35374632025900666463176820036080628,24015016763624158979734246875468791,2504646385162247045344412018594736892187642,2177945404801393765991652593900755492541438,110464539588396164927756358283170605962838247253778786959437165839414470632450985229067466821806953471]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 12406903159862747556541984605600070408506928048954170552955032169518640976723900305814492894233869416024716418913153774911081027640557513049853997252696992696659797275466412091202555903924649022120168382065406391155027827257546204850940325299671533666966643339009508696732214869996868827898048882985051877353941565175307365887398515207386575498079185310783593927671591206598800902971358101716071970306806002589283074382214297543962073927086567096396897216569249058563409987323798609344438801447841690038371283560649586644659308683686948275581847718460274893084116693970748814599558188150908490311676075419893196224713309523925936206500893035053205306197153474004860851193385569451955999219709706891743131630572668440685687075217079226018976769376141094689029361379336309234680146022111233839398441845690178858870420738342318823530453561967527222092689960375577359733323462534800244923446148024571739792618109353496987411420782984965902748495083292031460975676243092025242786416723574589182547795278783527498965286543369449821499510838916387600166389499337047595555312635437901883178672507332926056530330316451016669097273577680059807633830172999191060008453737349652100802151527441515584194731935752238120981492420776606033859267202056175892072933774625383274477324836449348315554046418942985911258477683473520911458706602447085928991114779076457546983133338829062738409326592554869405943224512715037163309878118615446940630576627976910002242263306233783304354609095898402870301653546488808675103350789736596517736900352874537866142035665726004938399498813396084399217524776007339928743491311338060000201592526188608925959474983923304908144305582324662397555649080917915257639009107228498601233298328547455101249501788472744795872237729793656867353968930241772672053509860470124714531986744024963470002826066345095789026114557526133354791026854849398974736686678570751803159957933457835094976799405028873996104905774466767776104609232658853983229722449644648519065694148827440843778287924934410411513258669667768040857048309691169695712540541275510671787039999967691604967256500984219846301506739658742933853877345176138141810077065169254604447728931850630330120242114397959240766157110253195491309162373996327705300092500202791637532971702702709390553340825871806030940660242863196154293380547992988801348848868044164790144678942247197115354577203522024818342898135221265432195706124624756842829371843844528120835575013746511853192895683837418884689161981578255362950674345365714092571473571715049541887026365987538764094475128797192306036473053356506028365876963628935617102288467012098831763420768724284744746864978389150973523979590878362097632622535121274698124278727987931023899186852804879352146560479960169119865830040245198452681722469479095806420139246974569842909785757221910807476910719097865046003513301101976865410989108929817497013925595687396735586283658849681814646455269452145179965912401651970242326935024923133525477726947126445173335493827781622153398987170999222814310908159999475521775531134966638142956009410562521303376)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [536913062948741953542361888848553509730249284441643318819887225345631814768616407089581459348760286141111421617935365,4912455596463820795857493038086,1247606453861272094008381459939950524476117302228919301431054021682792291910572415330528517759523151254546,44542568424457712653901311507502102,200727545010123037155373195676716569623,1312285673601271479247810171397950893986847,41945152189828673927506035142104096,372204367044940739490769006057225262117,38133366589275718217158620500136999,170156599834996748915238922737846850605,171281835018764403150128943588748671682048443011439821265414440180205885698015512051508898459897255975800182323547309444255814702,32453915510860388584745727925982255,3268289863133308068728265839665,40242687689799242288995239051301940,158195008424276026975758853036711875640,200727545010068633427437175704557556794,1229688495923849660323921921695402970251144138251042105151854108875081956941131127767481497813350294328380,30506011848043777671793419247850559,249061152369449182266397763,156866754083247740392089544685880349766,2674044785497858175912212894791,904031575804392245143645056591249485087655456158094409,249905249059177049409469909313231000652,220046932698750865074033741,1644360053834124834132871930343378427253838,37731098462881927887435202155956214264346623629474210840602558771278410068610000292702975370292186118443780641873,1125555034958903081459006427133239911998169583847478356,30506011845625926320801133582652502,110356576607101797108096338200095887757124739273817,24015571422417713554258430401975388,24502874220488452527355665735685216,30506011848043777960030392468935778,380176407275923842260080016913644009504578146004178019,148886598905185174033243418989930746981,289791419692923541869961864077247124583,253903155380969617994779963608614540392,30506011848043778158188776342066283,25962752096817538833002882751960174,42837340469862738669863241236419701,43486615319706200879726026239841400,1227448751181769640306098400508618672692252499380244399101414680204787406193517645440303035450359155889278,1236407730150480857148328169630892449804739081369182997241014636608642573678238289221826545423445584352383,45110475893359959425771834543510660,45434994447018386152554990564086917,138791064710,138792375431,138790016136,138790278281,138790802570,138792113291,138793686156,41944676733798531495709248820712589,41944914447302065171209562179835022,139867362447,139867100305,42269195287456958222492404841288850,42269433000960491897992718200411283,42270878994727583840171703493072020,145238496405,145239020694,145237972119,145238627480,145240069273,1211770537986427226639462383450855416026170974273164908872654196067371621971689840204434477867177437402266,1211770537986525010832196304544639562745400980899601852357114756498040863095256518822636892997457906078875,146312434845,1220729516955138443481692152573129193138657556262103507012254152471226789456410483985957987840263865865374,140937827487,140938351776,42593713841115384949275560861865121,142012093602,142012290211,142014452900,42918232394773811676058716882441381,42918707850803954107855503203832998,143087670439,143085311144,143087146153,143085180074,143086949547,43242988661935772078342186262140076,144159052973,144159970478,144159577263,144160363696,147385390257,147386438834,147386045619,147386569908,147384341686,147385521335,148457952440,148461098169,148459787450,148459918524,1238647474892560877166151690817676747363630720239980703291454065278937124425851771549005007786436722791613,44867086978116139380684467528078526,44867007691916920606535985130706111,149531694272,149532218561,149533660355,149533856964,1247606453861369878201115381033734671195347308855356244915514582113461533034139093948730932889803619931333,150607008966,150605436103,1256565432829983310850611229062224301588603884217857899570653978086647459395293059112052027732609579717833,1256565432830081095043345150156008448307833890844294843055114538517316700518859737730254442862890048394442,42269848960903835281478738002482379,42513475589652959781402306807207116,43811946032154885476094455557788877,45191149885203199064922868645237966,45515668438861625791706024665814223,44542132587345121000604190248211664,43812342201985809133755960339600593,19148456740462739700920832449975506,45110416416619516040888584421905619,19148456740462739700920826275927252,44217990394058842542234905365320917,44867027501375695995801217406473430,156864157617870763629943435240900662487,25963197756440607443559670334100696,40242836246231619887554211526120665,26286993318058866233089087030531290,37159692081219635016118158491751643,8550725082513184640546679641047614030521471772176868398561004399264652144970348775457574013681340205972427996,5031294213900534324130001360093,2931508511770125558515583161566,3644646608061341711345616721119,2931520601028285667213412930784,37322020676646271670718814619047137,3169281252668908119266956416226,3169281252668872081673844430051,30830500683885788332523516058834148,3723878398533908730527935632613,3723878398533872701730916668646,3723878398533908756916214699239,5070913132336882697304813868264,5070913132336882697309109884137,3723869935610413541557664486634,3763492480381300689683561190635,3723878398533908756920510715116,3644650234838872628229737813229,3327718237245794467389037352174,4912455596463784758257938601199,29856974740725743914825768683082992,3307908780684068547398021354737,4674761435005335321266384278770,2753282622960706511864854680819,216680227991626147811965585191812044020,2733473164185317259833700914421,4357848780225334956889704502518,3723878398533908756920509666551,2931567749578026538715247285496,2931509719957967308410813945081,4971874301531059630702225724666,5031297842006212819711761978619,4575714142308998702820923479292,4575714142308998702819847902461,4912455596463820795851050587390,4912437462133768681051288769791,4120135278462438794664872776960,280485769175762097949789580204547708161,3684259480983130226464554358018,4437086614293820249297305212163,3644650234838908665829293298949,3644650234838908665829292250374,3307908780684086572792722691335,2674006099871630507778622297352,2931567749577900431328611144969,2931567749578026538715785073930,2931567749578026538715784156427,2931567748397308810611199841548,4496476307207549781085215986957,4476666848432160529054062220558,28559851264043388645279596993844495,24014927634359034497631122274653456,28559851265248772635984480359683345,25962603507745050016945417319617810,3644649025913053013600563107091,40242687689799242252902669551703316,24015571433298488742719854550979861,24015571433298488598595869039924502,36348613544294680262278551577203991,3169272794910591342927906903320,265862394982951749853871815225852302617,25962722379003041012127721604519194,29856964829951874714095794441852187,40242836246231324739633639013782812,41216391921713714539212265485669661,24015403004544226530929624579446046,30506001937269170889557269914817823,30507200268063640538086415674381600,30506001937267399876005612752737569,29856964829951874786206165306414370,168823957093254055133703095283208956804547094123811,12457464827148775561757441300404352946065224329851992544548,309094661987126657784219541269535817586972334912246073969147224430282972820264688823922950865261684761821368012608806,30506011848043777960030392737830183,4549711394572603867728902718383357571207632169,34888101768912445249870628528559402,168166895819342624697683112634161567023,35374939035030261663501614721930582,1916619181316134111173579707910833572943191,3114405128405215571334709015980356638424259097627136955745,3308016377443467717803225060712,4316025317786677032014004386909593828377330828217324148092,2896650335649181557428597256690425469670785,30506011848043778176203183173145986,303082807254490927556011996220332709251,1101598097845098910573363447309292272316353512673285513,1904775369563556789294717221984641977004150072347250128057991431409779619362575764,265862476172014914599450145013847561621,28559851377683448706738262461388182,247859458934640286225929623,134471353372573996202513605735724408152606538601881,30506011845625926320801142173078938,353584789282056866021444330250694628764,303081509170366728758077727072353260957,305741587804228498985678562294759822750,285803330275256584802972368094839117221,10544766670267242386942714080437423178983288814222006818214,370988413289016453910574938415941832783067836341316067289942109553454846714084290906534030920938921876926021726133314061131158952,2193696523263840929119832732438562749629068201949569797300911806924548385171379630,1312262408297648055287418610448356491400624,10073608158608410126516603854470796123106257535349636237563525066271305864833180173673665132810137499582174641,250277310609898342131176882,9278237151391297866082677175252376189745763766,1904775369563556789294717221984641977004220852410501441072558164417015257533846967,30830976061325863755319075576911289,17841728735527711958463707473098543503170344378,2814900155290158384584053951477485707269563,29856974740725743986936152702031293,1904775369563556789294717221984641977004182740785406295964650266460982899494163907,75641853865062737813756622856123594567235415053774,8578345644592147443621681842175478063393738707085969541444642846202601393891099539060927039608319]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 56552322830094678840434702381977123102265466614328608009089151211320649396658095662207019150185232887431163087396150496105271679410320977222659417531866224074729512043905536296786377821183620261461803939587778989178501803182782093826327702622220181928396699892475359261091208228609625755684608601168125028149910707963772319905002619119855463051335066421219848974389233615872978961721981262379625847656647988870063103915953645586844658084492271566004105786600240533598352511086787849620186039209995618648377656154827743838610673386816440950562623533451582416046685301959042827415616677001295825445943434927930719478012183247665460605538297591541136591109259591109879563558992651133613203603593688466480544452850638603192992569108264796672002263343594238332535334400245967578790298692475668753385219362026425467963143381460877479734858532066345463562853530030507911871642306501100838240251491371196701824655091907944610534029242051556829633207153436556783999101486198091108914256360335487383461257917150355319948235340445928064264774787841257317301032349168372626939741743295979121705548298027478025087023442671713866212386503546941729893265861858348146601120867833198876096371021502629155775418560678378076561565256395847239280259902615513067430209431894349190704622676492474712822239449629724058932463848227271176400020788734556771798895322953885875523658489823028594438116900771972233373561952624018485343733305035422974687470816998259757306754873119689371072064347191437578805003307787487835865203434142954997599870072622975966128755305592181172142641199453013786075127667099652419894039472636207924129696420526111238817587156339013043871544631856009260591345697782123380858042257284768826366964214887928878155160865759287110569008907125605361645637213147157198220167406424981409246879202166090864601613603658570309521141183404717766920149810320088008899366759111522705035338753128357354572929790415376842161892515351638043179521219651183211215447206928099794412636421246351007260864533122478364475699921236242041237451863955702189515876059813126878927331674397911532461374986110187681555800651779354305171993718474027871467147235476123639059749932944968925561126088772159636642550260420787097985837512572498153477241447753793786772185557825696679379246141918315933698272101584581052626435545550087061483529027914739801501127175702120388688394746884115286231892300057456215670863936820968814590493344402381991074852742251521145864966914233682260680287619917052245172914950803964039986884937419511495331846906211070894450026242954314397388571491762842290249892545075997275317260278176271975618762640100837294538971266660311039018424528660977981395031281640253120981754363321535281221260564324666386287850948727529936630275766125372054723921301682469674939717864571423992734840952117826694565875084222485976495072055304761011987875779656691436919045051703381390301449417016763304548210590988761314684294031783849201129198107266924326961870483347709525863116864655518410042659533890446249478735537603179115370392075692455715983111297880557844547805380623105239624699502096367244090995961114051508156608288004150936532485132117537294072964216469650500612019494867526903532201027538482030263612611388990674820559668088973727398716277034615201324849486327084185338201442018447404255193874053492679918267541175092724829993809925538482904940855674020300968889284486771316818246080771243954375171042682168570830417738925661636289257726670328481769777464043385326037413651911485097062028128480533370637577846024340959035177787246815862678987790362424803581674244591386504864200921462982002065555469664095225364509967420383838294328882220388374744402941586894845058642618411269826910744121002461628496138428473946156771076213337893300432307232425859477729290685075223717218575016009779645942528914132246282819476766347980066801267547319850546389237869326455951398685253694471061247286643202531892416218)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011840787714159041206554367527,9278237154050159505844581954468469255332173361,303082807244587407241764982834264807022,303081428020921273522829946884962129523,2814898823222011153470953464510555282019956,30830530399283615249872336041449078,305740289611161949215212099532488087160,1365000886105453915284365479833821119299648780790863482,168165110917787155334188282055131666061,36031625721253569599863624682313357762102699156496344451743536491100693453293214666435418735460672450566919283669335636285070,244591987919657472651178308204752180933,127827311226590471929096285410773582508576591401806992074612970990257881166712870275225390,40242836246231324307301269732038447,11329829479758081203547190834908504115989190451,212690516020836410021178806148493481780,212690516020761455292052988652118087477,353584951541336113086410922290035365687,1227449298895594811269929448477610455736134548558550710394460665203854820667158644673588733410064742848312,1229688495923878189272046368953954604871369328045609889286086710133436191647042789146807403460528187742009,13470597561009150779875443102776468853170018106,110356576607101797108096338201424233487612941473596,1256565432830011839798735676320775936208829074012425683704886579345001694101204720491377933379787473131326,110356576607101798487359663146507944383646524544831,125837411196954171799846380216037610026783560710024563657862115983585691876133181219149651,171281835018769328701535298203503444881007254534969230808108037530169037711332701860854817055085349690782442964727799963923355476,233962301564954217193286221088143972182,904041075565377921909525143115272847847696676619229018,37240900967143111301280301044537179,309093760146761433616794034903352739414520321920119826452297103661066459213768075309831996940038103888236827155470173,309093158809747670021369692481138992239058124878367318714090316849267580869437753085699969807903835909192703818176350,374370540889322322521903764674633942822222201760621112019311720763777320818267860598117156765286445634815514033203345914090067808,37159860451945310204367207345002338,285803329859305104825625751834766808931,303084186616800300898129499820508059495,5787373705115954696724124158258484712745684104637124974445,212690516010896621932289288684243523438,233962301564954217783582020451196475249,24014927625896553688260121381279602,265862476172013705378482625205320030067,305742966938750860027394045231904462709,157122889892056890859388495457617181810532623488886,253903155390880393044860577660962051959,353595011675925481313622101479824365432,34887794776707664004217072038156153,32453915510860388548444251754895226,305741587804222453913786439643521488763,341258444614200906683808091031364788934652587824748413,13484440867724141226532758469020212954730821922758210270077530393443480186964136398832746809628543,285803329839493228493781202322612230016,24015403015424263777570506307540865,24015571422418008684149211246237570,6151529155665165264827081085417115442511428722723173699479094826013662787370398118010773255412060608981350581248593617403156013881759236981100513725955975518094,1050914917489697399614301395272908504045459,8378052045181868485467109069778247966297298624693664903968212535700176322283213389928985778034617,290164630272428148320376762,36348613544294680244259755021211601,8444846462806144284273175053914130118073764715652165157088496538116511688988118699633739946891250,28570133811802749279421428703276507398134963305987962684739201712994290995197689914000872646746697242773464267585352132862799354834788510874767095532838138727713783380256593919]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 46531750377460922794554432462074830284271553584826536560161764821551808372446726599861553778118459401435869665188220710156413955826110553760053700691221935628587547396593101304694002363919213556799793353176133997224008176577237016268483309846498024728434449757446024202866387440230419533787818225542068590003667062513305992385638134733288924444464557124141648402989958677194430872007088494264637780549830617439978126022763097809145258365000727694930680148656305926233412849425171947309599806887247223962230149703734003676550895373099501929189764435040984648723644838191862368959316249301773116395923999448376538411465737008954815648888375463081824575901285773751868432366037443751548090804820970432130133684583207902942043805573676788440136204877168367354516171594736546724046811258845696771451080184082200064192988064218165710770989752502104136271408442986820840861446631109917720288931233368314035979361517148744696863786592766954074491069217144286563438101206554486793065469852695525641632993762809038618308700571699563883850450472327328845366656990024639686150414705875810373762140932787768630348926772871672343422663398210317940383398299737002637706450571124786425843077966152642590182751439332020827693155182875646971154921417471005058434865178038551461097422953785906776801139187619232684440626270887210605707294130585004641568865632754063115325492888436085157971712224893228313418421790548660696979491124750074083995486282096111574220190774390670182700440676203782574699205444302531428799483846547050562432009104572317171429656993677016967186566055719083393994159806983710511576156419256320817741520067611274393519787831711382802193387044901597748324939054522502656769311920951901122960564122217869443371828945261322287382739629210875249311639638612384125013961630557880111446274035364046007401634485288071241739615967646342235791600066786470382763025905845957193670557443914577075918173037649624972076702804408371814813626106143825797930966398861557785210830338075756267490143426159179447476764037512707155079809836466894610889603469372071480734899470679052246452241584434111056027003417878951958327420421909247629426586011738873232676330095475730049871727584319996704133831751620658705130292737240074724514439011242095984451502105630231150127678860013873075701964644168161203752524409261994528428820153415954619069025346973852890623621622420289682719126803906904457448733476456485621766158887065375537673007946473259891176742715727907018048165558562004901530070193674393236970871226547246747791215145248783579941124874436070764970551029883690022323438847825651685064348639141268054529831571477894912265789062793397161767079587025665869278771103606906195672617481790881511831816482694862290738503808776796991222151304639324522021063275745723038457011467578300497174402856771534070509064967108544770930128287318354612462622582077083340034773925751804143352278185328046602005004025663347209060096148882873923373806209699948170787000776139244600866327593878456)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [41216391921714895419063365491628065,5467043063247482092334091999266,30506011840789780032247875438811171,303082807244587407241764982818158680101,30506011848043777833923005833189414,45191318289781158529746954191280168,30506011840789780518643240049317929,37322139518890043049210806425491499,36997412993724048717548217946085421,303082807244587407094082820692123064366,26449272401930183902095359579625520,212690516020836418285482280756957943857,36348613544294532688325962169227315,2853011777545171869053897302618575758235700,124842704015700049481795863356862186883349696169671981597009756818383076436289630731606070,40242836246231619437187652528805944,124842521890491403319695464657308422178452198444030820458929639460969663414012892743309373,337644682622688423272516633379289798718,4912455596463820727671933409345,2931567750906282192812317612098,25962128096456822748526503732975684,200727545178486508242608070025156171847,40242836246231324307301269463537736,3723877189607836898926196955519,26449272401930183902095358774319488,592682032651998220671596507976671092260203710048737666,69453588510942877207498809201585660062226167585387279860472108929942063918386319608789467545297066477,69453588510942877207498809201585660062226167585387279860472108929942063750026474265977750159016172019,625563370155539773479946795636481520179610656823297726858308638897000172881630387885529526772680001204798504707627519]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16304329128840662676252632143838736470675372595096963176055750820058167409143738739674540304178543734856116049937299705446652659705332596866305405736786915416807642089029143024841964718082710304046988183200462625490813448962019658916649382718006331316194506414754251119874108330226376220997853738025379536148353365643437181678639699934854701468088272026325294777366442467097812694405430830945505359646318026159886801185287333345780131844028095317615016232386485383678998223445093040264387441262813036686108655442949243460009203605866527741395417602037233700290804336206220149883824295117801797010688468462892140302822319220161253629445925987885038564582502725824430647868352330189928258133148524553867279659845068722032936137860117253097632619564001452374370462214099045051219292696221399382670619499175759707048472550606164596024145844011799241222490618996958326361282439819454186099822522852497116592099279100606997731684969279443298753273911175781660660926946307469848064527571896700654705205360099931961493083285612826734720631184343814813930607041189821183793138676431699839105183769646896495600460596708217481526121024880832622482708443841597936617614692535099413017477999202683167315322083656791608972101340352565074742698980741702122163299751588369570492817753047629482458749167683299765868441533642895793830300599155415249370810722403941028803564257390590850073690972341278567757963845363837231985622223509547238113405074469251300685048560142507044833285554458844572693899669660503459801082902598502187660564025485046392977306683572289370902113776273382138598593749749885620711992376391221306094242576257244563572965616840135125396105638813597122040277150101720047103585069549837938084686945459413336215758250016869258384328932276390668736372415932173145395580738519689030544042681581527343612696620355145474377484504790776846277980394374788441552411131160772933558040085969182952591807107426997035551057853295238752128170562347459451039669393894932470379222183047580633112998798813633787557899300129943165313569898640701104669931889631999688970470609875897127398151824190078547142066114280863916656563545357945928337308650189604891789674034618110610067045620572887946156559273792837298912990543010293433326707914655571791397976548924955001140102598857776957170851244845796232909428621149842025025863059444296215394398588456035455782204521375307258967367562397200937007543409049106826976560886135846127104037601062708155483519584484081856416024948159211657486400398633480950948804556745697892030870144286880906032537931950599854175393530110449608496041011145721401037544720252245527604382423811428120068806340151588368760127921758813988346569196914185611134263067617679070231671526927917158941173223333283829800355894746707862959852933680289381741620374180476000691595427729449151473744990486756369176650511523439641505923086904927331417598669275764645325)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [88431287059663199562113333663126607758584455469606,37272707767763728329493570887462657644440141797927,1034939117892725394407149770514289568353974737854987508939824677520295291899781470507281521194,5476929649892202222477537253931,309093158809761108489822759306402336877919243164584221289788565738839578701396049920495715599755124740989864282004013,156864157617870762744337563727712852526,99064257071,19148842992262549350840910433327665,446096283949101959950211636,353583896776798888393265819896591227446,341261002643485115789302611318191775471798352944929335,26530045435023261973509337843341880,52093929536524157819452,1211811549838758661050758378043189760458355707237673215078670022762688155317385038194688450982554753931837,309094662042184066317410572606933116967520992307963500736102426337929713624256309242097920952187663402536817316174398,19148843016445345784024781799430721,34887794758573481057614517123652162,28559851264039846780347651235781188,289791500535351403996074101564446775878,3971604240612295381216374364744,34238985495088146722386423364819529,337644682622696886934710375181049502284,3836087548218650282393803440915119821295819342,25962128096455789640779783964760656,303083537579696609788990885333387450963,269415772397458143863466829732639541073837354066745941,24015403000916416018380015402785367,40242836260739172444772137492322904,186104251986539796595883853344057596506,204715715923878005484186006542571313755,303083537579696611560004540344373090908,40242687689799242252957645939317342,30506011840789780536655439535544927,30506011845625926572996116450417249,3169205089899388377286107470435,35374384433056663080426609337604709,30506011845625926320801133582129767,5138005863614841830040915593902010143070290123327438977273496287619748649104628262623453242744134231459469929,2955855452891219284331082890535930018082352403405415558710833002681125456430939858996994335109338552108458821320467303955456556374642,42090544034732784271695180545245267092031816690298380101824481589277107161465285758057769962906587679033904962163,3723877189608053087101741963893,24016086405474498940258565040118391,1034939117892725394407149770514289568353974737854987508939824677520309799600164864592286161528,372203474579310141894088338353777875578,24015403015424706445376282910923387,4605846981698931045805168430628237177208226646507526342499213475247358323948668712876671559423179025633352317,371650543201380996184572780083395886810117745700368602348030504076207487634694539159318810058719555429400983699896810892691610241,29856964829951874786206165037914759,1287202962679106736687261877917840783126101621098420872,24014927634359181999515119844039306,42090544034732784271695180545245267092031816690298380101824481588911731752132560839842857863121802417410247072396,305742967166545125882749791263095397006,25962752021862366931282223063636625,1377018814961397298710094143134070100016189727008234130,11280538132163766671033091220603819863560642821651993860756,3723878398533908730527935535766,3644650234838872628229469379224,29856974723800044570455812294875801,196739779833647096794409754901029821083,24015571421209230582608956893567645,30506011848043778176200975827376798,353584951580955029456525739244800514720,24014927625896258540359344638302882,25962742186043669632272908510730916,186104252313394660267135303733100157606,29856974740725743986942751649831591,244591987919674398055338741975812840105,206045106198746787804854419809362549419,25963197680277837977869680838187693,42090544034732784271695180545245267092031816690298380101824481589277107161464621144059877504970099746706745825968,32453885800303577860326058170489524,42090544034732784271695180545245267092031816690298380101824481589277107161457974679473261538983338712362330987189,1043789682923972734441733354620070072085140597189559130683716357332110857540266352292524844821944574515894,350936555684355638941192705867319155384,24015403004542750683297541253536442,41216391921714895004714603023604411,24502874167286566609022247913331389,25962722379003041012121123461012158,24014897915335315691232747059419840,24014917721167018437698118224190145,212690516020836410021178788556307438274,212690516010915964745421141548668558019,22124680539817591831485038769703506774580435652,36348583891762914624417102766185160,37321971167507476194809173950995147,10055260169681056921915014919600813868107483023510059857547637058218793168020303500516239795354837029912419021,11280538133259982205459231384879482356524236259778277808846,212690516010925636152086164764332399311,29856974733472189069193388112517840,305741993452420571576293064305409399508,47489407342369670171249490091539455781507423507083182270669448663978744537,32689002921395632641715080909346901385372881898038893614646134302807530204,309093760146761433616794034903352739414520321920173757864966824251084891174940840985908256219189221764801384109152990,30506011840789780536655427723369184,353583896776796470836774495817057770210,212690515951494842859830994535776787171,289791500574969112473224703885473127141,2552298233192628668995632880660686173128627996205368808297544247406668073756439765272613990697466252244558953530194500326,359053624936848659371367147,41468604950067456088815,455767690506018993347861234,4912455596463262281318677256947,285803329829580036329624637465257286388,14585809183118492778537660605888097007202157736634321543797381616453210993505779100499105978358520,214361554361893347664132796588320555817601967769850746437621519977421206807500839788321533,25962752021862366931282220647488255,29856964820279139865504664390114048,196739779833645886687998519554443844355,2931567749135250637747737107204,24015492194255199235868844431809285,5138005863614841830040915593902010143070290123327438977273496287619748649104628262623453242744134231459470094,42090544034732784271695180545245267092031816690298380101824481588911731752131895414508956296791119063785310100239,233962301564954213651295159763369728784,200727545336963393126781705927613782801,42090544034732784271695180545245267092031816690298380101824481589277508596667565265257390873655622792167513234195,30506011840789485334709255087102740,3723874771756449886640411515670,717515520338587668906927355420782432123262434069992700755181083419,233962301564954213651421278132237015837,204715715834672573900997489475398572830,29857420400348812579478538015906591,341258444614206373135644478900970740532382366043314982,30506011848043777960030392468413268,30506001937269170889537466087021469,3724005336778040008700868696990,1393956766192530498694738193133043866573730,24461895493834511054916896928133194784126896108348347277641711981937346571911093299410214681531236368118676876570027907718052,233962301564951795799818071074105236390,15701036897462899443457835417573237702834265001,30506011848043777960050183677713322,2986071227274720587758410269547509128921740247601116611040245031538647632978332700381714607336910449587587561694848719791,35537218121318102842192608975625136,163011393024902075038531793293610792933237941109489202074517054736216657434035421948562994669956666680781460332016215109492000022571306294195,19898851687610116581852025548536473746733147108091943612611945158229572440678152093330443685297444663181330606935573133392818372564065204,30506011845625926320820924791430069,3723877189607710771739761482678,4912455596463820795849171540920,23853846944154740722340333189536698,1916619174420104949668499079423309298801596,1125555034958903081459006427133241683011721240740109246,40242806535669791036232736749165503,69453588510942876964813424214340875542989423321956211543915068645127756000751903129349372427597093824,2532091156969673088682195834713800042326808592445747307669182660313257864306809756947999491413002638042755050897903033282,204715715923878001794837172006498737091,20742890757895561942477829043949210134016113725245515948599866059831312687488905925168396784789301530641296211238078562540484,196739780002075849433127916062397176774,2901971892952276043554826052449351789288391,233962301555043439782094429789128498120,38483182627596004222757499985029515559334510737897489831848077936936221204203526110669855060628777875029587237861,5068891271005496168138953139528688148676080502399842710110097213398015]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 71832841448090595239841568474884127889395450820892761788239073197119332844196142760371065546711400141441347541721798669596218170174982397830134918720511958905018738209416751758882907199409488555995736190747094831920740625519943266275746653287807339132419517287954907410850185170330062393258793914220483433193773492437729388365991104791002497447957891910123092789974305757388070974294004227634775717081364861458960936836189280331781910330991452190028978225018368306279692950725202885430480917092341928387187498618421364075766725812705771921972716128598816603955979576364675916905673387671227621890371587393660946840809712447009288035033970353871415900567327782310081108645909361144898203787996176686613769101891289116588429818784509689891702155110392683808473133378473154980890655948741808144669972118077975079404504203216958830537059560437833464266231498679672462354782491000420031973390851804472409042040565595674006984457637580384206078399343749017356168626550748144935183769009805675600633292260870846246350028007507548617095287086807315445491887294049928067356238150542705505346185490048989854787918618391761160786977105344641019125928699980686953017812710052702237104912623400743929020284083952865202608991842254893436607652929933491231217046653869535549652805326421932672327334277874127869298916863047967422855934319190845698344525403670542518045196575790498313033341286344889827226806841316277332860314305258905203614295111966808501845006340376757277511810498020416708773376973471650164967937438877007391219151743212353967932071199058634666091539840632045967282522851490609313085203035237457287317646909431786107355067505929639473806765138206869562120963251049671115019154445495936593961408649331592539722028756176874013932297533679510171882608841593350057169535296781566207720133038512875575592407032882033650963962955787228913977821669958774506496315207730483011073868751803267028110148639750714995551459745149897084579562149712408409126314333136381659257771351879628294816151601893260089062244256562556991157805802026104574835713939032287224864191281956738497633240303681644983408615088933813236110470172485209860573182514317610307118900741183216528025847495334456978321917703774218220913917942518511347292883173399593231593891604438653795559576676445338762667521455519008497587520144132719071985417421564203991335442522877414736479328717229751252541966855638020006047506269817884272902577895867409490622738780789025762312968919002171608058507205004857020742265659406940453918104376015016097856948046389339519317626618298215994472666152943085806314841634121183718053515394873208137396892416882307844212635834100558826742194036225331182778462598153979842245858856887103044171238912675141263890010463409658912212501093660606146931971661578246049373243282877333967971654674777991540370676602814908945068654252752007673880491845414393253702544291309201834917085065988480285701332154118332521541378076000353026391534659998615844732916775201056064111772869015999232101747199866531564768288580701668844081296968184071787936227791833876360222530589766761448122235462549833685483805424065905878282968287630842718501447670922692342470320769699396251826863856637511302523309772666715429069422014401261305182068752007115243793403953727250441540734835158492973005357021957287949581939692540800488199811682514815238408349643104778252205449872641520812811250148961235507415253396997804639843873219828895008123554647789)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [253903155390880393487528398838243990534,233962301564954213651349200745378913287,20743072350664215480684490893445259904773732437216881714325944746833466953353746862412717681282262974882724163801180205587526,28559851264043978941089957041675478,30506011840789780536695022758960354,249905249059174631115108806890540539108,24014927624687332720740317417151718,41525651341524185220874778354451207529542670976251009542236571673647455463,24015571418791378817263514471898345,110356576607101798486824804139141376371162039459052,904041075565377933208449875214025093337189220350172426,30506011840789780482614431218179340,9024291662490232695854643721978398610828715440780866493713,3724019843887875353464639593746,116933333969600480352173641170382078465030152789267,3169277634155644630609611988244,3169272790188170816862733475094,40242687687381390667784777257950487,212690516020814649356425727430185983256,134472424053356800120242930429734680005809680686362,25962603507745050016945417319390491,30505942512520360158487805540703516,4912451970867007538901256019231,3169277630613869768457377848610,30994037522090575153807239197203748,34888101777375073651259213396516133,2341300877396022094652780702639967132097830,11062503686205093260427672151650747025093369127,244591987919657471765212120125478968616,29856905399157844589160423312858409,212690516010925636151978058582066208042,30505942510100885079679265815665963,354244615838900884223001227105633672513,5797046794722860128326353770939874973328542862633225148048680883330370,221990000487332983113164691876303969603,285803573386873259675482277098955414884,25962762000337853134059480454012316,35537218121317955232211248051068318,28559851265248772599962280142052768,212690516010925636151978054180261371298,1034939117892725422451871598860167357285222846753111727985311359888682120647103259720990956964,30506011848043777960030401059364261,133425569190,2918342006501010074058212544765454460198311,30505942506474107620828778805763498,150928677996884870682419448567859368677907781352715102153542437212729991030156978621826770409200131541,30506001937267399876005604162313686,365738052524365535835250159079850522851873253814359098336493684050366890115008589784955704671376676988818671565643233,1034939117892725394407149770514289568353974737854987508939825732245241404631453298083745603049,5568291553706675194336338101032273055706739836596903104338838980049842516341039508464731690737191468251619890978374131180,82974762290389680337667352706067346203611266036728759545703172706007439281889559120772895552222534498339573046780,9024222758531987348318829441224774070312936649121806228991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 122110101781259421640957188383763517152872090584861741257511514928001132781192973165131401571870230801950296808603819770499865284453795132640550737278694234208562971348668985793586581298201449078026149782095020400662821639768351208395914749270132055721004340693195432424495960382980332503544160187582002752657659473205030852916305710182524375364948179536248501149364477979867058752192246382557514509985769070660981255079414059345606087246471081521756131921478527428455642315304141496206857735454149385855362628352011380534718474517334411280820293289361034880135501019295310136285160198876162102361599613634143213232099111848460497413378519268024241660674322714564006530829227298210042411042874728532269090840722889543882865292850261733268636497278764010199354411854806106165175313995353283113648287484750903182248949627321722166038718790294751209626831454614562808068321484785943152770566449352282465000723258242818281460540106502623109292059325478637486919139195781793798492412874747440326255388906932868300747206941914843440348223587274952221942846194881106628606264410604043733800579403426313163056033913116845215336321586392958024272455328053112711745447853212488612193155129042574601115696693177349018392589501872422133105891511081551568456346184917039014976154982362779603379182460319372438902817577630268828586241775026280099079762985078676586643517058377426009146495223495421507607168190341899037708900671094148888035962248105255549183440953342865160180060846588484339821960113255458575258116633741817819985922260049505102399036132827247292561679019408512549154207962035525861467334183179637024778497186497076992087601194544617607599342446179376904343057963946494648582643260214620200899654037716784867337164426886303148528264312419871301150337260027294360439906953539337857504318170672409759327860425374359934501212790687008958809866226313395267215893828909066811942508523436930294996913504098438360319138418370745413215666811637091564445290025194695072696296819530149212768239061869808277195918633249583962165354448308301070558970571431377230053687816276440133904632041528334825453029029917782189102797646976975556234431422627322424761521707940895115069151099031598401166256652119940511222887613469535306095565776549915808309850184146297467080937721676154079611335307835149093693684599112969885900508688882469176586527735670069800167120728835395596261114700632591355748305128824103511582913418863360555596075511978244270223157443536371214613385495755750887596226680983597238572326970382093145339591504701357622053815997107359612831810328864678875538890098478604339926322840009137592819977452993125893707350285224777188474730220332076956785974529941489201445874913579035785422303320365164625905162303515259538449887807750710142266583206218268217703683738226248652575248466920537279644308164092135728696894356558397515083262821936533067593988059950802540111595859245576456011152509611592684042418009640081210472324107918152925314520572701632891592648)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [13247339630629871858390351589822726927346474499,10128755161854237961440890175197461148593344461003833469052875849461304823359257482398935749747638163837394453,2814859607507362968965365026380577339711000,305741587804222453913786512211288923675,18457473106465788876237709146541165373279090658367571142000823887809821474415623159651693188193822,359057019408000589192338977,200727545178482882498184913062997466658,665273642015318793410642973103405025270827998273233057873755904513717060577737360326880490640930529975847,5138005863614841830040915593902010143070290123327438977273496287708951629898913014466425329198119255493680680,69145754588289803814379571264097858696756056809355049638146510674997471522952870907693176998035714366327692041771,4536115777825355249546074103340,54455112777958980427309,27422946905149826026989546490666542,484814970777868088527396399,19148456740462739592814643741040176,21905774882800077508576728058011185,23853123972658047252902510973787698,21905457970150020451226353882209843,203386325559850936588295129537867521588,36835133924361464179372770690440757,4912437462133696564074226687543,2931588309728765365812755439160,4437086614293694133112160034361,25963197755239945819331059543711290,24016086405474351366305971874012732,23853846944154740722340325673246270,25963197755239945819309065552830015,42090544034732784271695180545245267092031816690298380101824481589277107161465285758057769962906587683434635828800,42090544034732784271695180545245267092031816690298380101824481589277107161465285758057769962906551650236885999169,42090544034732784271695180545245267092031816690298380101824481589277107161465285758057763917539583814142630403650,42090544034732784271695180545245267092031816690298380101824481584892423756391391748116828108464408963969823383107,42090544034732784271695180545245267092031816690298380101824481589277107161463291916064092589097231968443484446276,3723874771756449871246443421253,3644649025913053013605127528006,5189555874714732338171133435463,5348137943378281918468561477192,5556111869978225804651614346825,5159816296010221388152397012555,37731281987571297157887032788932265254824339881343199969931938233659431222814636917603145188915376764926889664076,2931588308253061875310080958029,305742966998171982208312261200453181006,2931508511032147689380639907407,3723874771756197669658719723088,3723877189607836898917606006353,29856905399157844589160423312760402,42090544034732784271695180545245267092031816690298380101824481588180980933467109218481738617550297516004270513747,5138005863614841830040915593902010143070290123327438977273496287753553120296055390387910634465276828997230164,42090544034732784271695180545245267092031816690298380102265864254309375337932928169187777010146177427577021505109,204715715923878000761675388690687991382,41657524977319446616675792362226858838780171886168,37731098487519666563699067298144816513417876362864284825266520712126782121160033629227807454204661722920188485209,1377018814961397311337922372282001047773227418799971930,11280538132163766671033091220603794473461703446645128142427,1377018815095212671564847581162046185396555404418621020,364510647860683665497852816106873672964079620068495680058623661076495072385050378464564771403431451365656913661501021,14274088619335996136739946431877354068587585118,82974010016123580848222048596028582091729936508574845883999360229976255551546189865515528031662239655401015582304,110356576607101797108096330946540970069349691235937,110356576607101798487359603907814437536325272084066,1101598103331327228727746741793955790030711895700282980,1780494285048644137099797217912433928613178246310113418171705154756294174821745742058409270885,43829788191502278696550,55635704398676391730791,26773830569670458128924066040618600,44867007741484650152229848714681961,3723877189608053071708310249066,2003795266946437167717275608908047674515051,16772077008469367557939073700137227937635114604,360820050377071305521040842085456277940905512820011843144282278628473167290118489367241621452799774915825586092843237252704345709,707647313808942886758588106803519180170626963419207819733783551598,212690516010896621932307325074059075183,25962752096817538832985289760185971,83125069004480278261100165385571912407174398459471089502617169170914919255469600576547863157759867241431572782709,1211770537986427226639462383450855416026170973871405865905169768985298238280754206555000067930894654086774,3169280043742926342063968493176,24989711405600417246976269611572859,388070205934956382462779006,29856905399157844589200000361733764,30506011840789337598651277476896390,69453655358316969541393652000351484806995844191934379290331439723499789691243228932825371072872423047,42090544034732784271695180545245267092031816690298380101824481589277107161463291916064092589097159888858408656522,189560776364848486392351563270804194569499036391561395261071306758869828164332096159493487534068886833366411250016608903873273483,4565814244491899177523745824401,696982703249530636004604049603271368777366,2901971893439123215611988925883110001843863,23730502899055725998205578713843124680462212765,25962752021863399894898354881601182,41948588736767976602444545603509920,25962752089563983933311912147689121,212690515951490011878973037893922070180,8478221253777206697809959292723519002542431956451661035761422255161033762515918895094156681649829,86177717926,289786876145961771415217476801295687335,1379891026102792022284085805233035492059599740128206508,69453588510942877511248355604282020294866041386658400614147028641469418728584289933200505524006788781,45617381099067887196261944875198615945786256662943687435264653801618017918149678686309905227560213523107650211873309870628526,8458991859568465378867310029464207520889873761080653496401382772821929722186718572488601186315167298966626245,8478221253777206697804531538540519805881952066529378790080800224629831861076569320843785753698246,244591987919657471765518364900140163015,42273107290426403329227701624086474,9991675835614252638611677436961386096025935823,2896562605546675412342883480417979241406416,8458991859568465378867310029464207520889873761080653496401382773000390130284602665589207423522433104311590888,192419652233000014769701900719462250298632180017326336389984529557135234972812036467420696457547032335575035521030203805391706704825116893183]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7336275846018819559139983526864715493852237549222391964326696569818799712028389350028780258884377996815234356779686355273228109559657391440562440914792207667344467345402450306349401611514365480199219492555082128739517445295358140171442764052372916776577129115687869982704637138412621871384407695389182479049461292459110143954587410108546898939456600559354647596959255665832377451069229516273900678310696828804316873132842131997289421832096864588621189813911606512954267486752164161110332618468943963977196617133732363240505866197169822246301669463963868617147490344545705377798223698385276125328922696974184805099284074643508585068218505710667605024942130178922989092297223539099554571297269813774490146844928390280255016368972188748056065751464550381715118417542735661138024077427274428565243083707530309830271369269758837195429097732402194686361503898891189905708717953059754145720595669295594783500519766002876859561719078733503488177712214541341386650115188098503224619188118961619253826131356138899451876182519526762338425440963779618474137956582698764024948747690702262773806178220510533837893771690508522135178787579764037028913034999494621372079425085727376449640629121883172146482657527554756111713674572688041536965431722893362586621115928003019015814196778113221248615182193497833702767057307176627598564602049692171006210175035003239824188467811578566056615253232832818083331197370558865309913840990175204002250620887373104083731368727000966424033757295371097723239213623732007313979459899557154099707570106798826768321710915242308555926479697427323984196212728783498834593645139022163414252321551008693271359504834983166524704590350195996648092800738179052190872714416723171148196753297262272249643869857493047727059330360542882496517907194287047836866612751462790296581345712902271269708057224995034799442131860049248588371550209343383454913805850200604211929256340568980477774293311698351216051833127738947171893705689928506240012417615114671597030065227405895483278400392790036383838422285855438197501844611535811649826355650134075682378864964320574835597907619420667802752540498447470833032944838744741857716246585326975873049396318819010857315860577924134925969492808028395498308121754986281658036314215192840210491052517554830894639576608419934118973356894370564667664440209958854401834029105858399748896217899733632157374018281918645121737868903337192075792864029429260216156633394788638565505427957853153789423448718583046529956583783489848650471080827553684364161125989829559883323287373082442389874274117274075122009641207308777828682649434297743070768072478614638798724807651719741786635125592381415641761159214873174464252371108502956232182142403083412735123549055425447003904713130582062366738846261236238060148777632730809749384983870887717327805841556921673178777419854416793816337837164201703587243192245222780631082810183212472577630840496154446901621151604762330775886644393835248046391600340309328003065331939907789628398813180123306876702853946475302232119735173003861637913188535619947889742477992243567403417434619134945965723955248562427269416778316802971685113301546479246811643980942698579259674982033766432059779773250688202136464295767203636763850950108851470700)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1053713460474265207640304190184732580617089451913912326,1053713460474265217610731152670259035332416879492341767,26044337276614420681155193210347673,1034939117892725394407149770514289568599185998476533701126287255074922833224541381489202405530,212690516020814649356227553649929003165,82955772062,212690516020814654078954333288272797855,2824648595312893696030530920666310475922838669942164109673645286845301242812199957106473682141976601835953151596512256161,69453588510942877268459211856835804515107061278555154961958949848750605349966516661146008762422763682,69453588567981377486174921678265811403022736640012093176136661895472993104705429518449121077147836579,69453588510942877997048985621526830946383899813641261830584187085587200176381352436901693739795325092,69453655358316969541393657428105667806192504671824301572577120345530320893144668282399621443800375461,8478221260740521350192304423574019693156038523868806834431439985664373148678235520627464862802086,8478229413857659052234515918910595812136891130746943006149919704630810335135029544099623351722151,8478221260739914243917833364217149848333327327736697160264844059932988908125962047893090024399016,69453588567981377486174916250511628403826076160122170893890981273442461902803990168874870706219884713,8478221253777206697804531538540519805881952066529378790080800224629831861076569320843785753698474,69453588510942877268414744076065886429933303033718537283846173759951978572107738715837469873355727019,8440643870640544806783874728891553177587128838270751577761948028127609189367097924217220508956249431128252588,69145754588289803814379577232340946031488086874739426507526001675466732373447756353495614542775723070204175032493,69453588510942877875543242486627533510504460654201454048459647259887716141791707821078348012693069998,69453588543536945770235191961653556841050177151206751191674399263338296872170480542004644758631325871,69453588543536945770146263637119298002964874634720078878443087915115084918988177117486567475067855024,8478221253777206430983370920053060145964580751351154792044861787731847237741264558476086623707313,69145754588289803814379577231976695614195762673942027399996591880471281091125480193260899715949678516728198439090,69145754588289803814379577232340990495650354004158469158784245011623348029121867959472205694487982108845956767923,8478221258750742737330101422684760835092049283740321629532286081022204288003162806506030058545332,8478221258751106987747393746885558234199578693535317080814608357182439002829988851059506035138741,69453588510942876782717856532446917573891040500018551674042186877652456387980018121681512372325425334,69453588519092514054087961011876637323813024963969199715590516611339262348243010458493237988157399223,1110982845708758875285018947222201561976761969615229053690185200949308922480216394132250116484939017986232,69145754592773394393844150319551411219263323617200525727047214791910924466344449183551991959279192862591782330553,74556796699002082970295297766558154380443643861103867183382061685079397997318019985964281200204240783856164249786,1030352034990357918233909653621414350014473316015017718769373662141837449363961549873072290176468502290619,1030352035057148253825964783417079521548873474382826616140512005647591550662192687023154311723747914129596,69145754592773394393844150319551411219262881824549553209647547595522466360223429679462089637703925588422163538109,68544527687098608882677476207288131009805080529404002877190520839494834169929468215949316427276645407380453040318,1110983392621605205558653349828402603439513394390801510942999628382606251625746476754498250470759392714943,74556796699002082970295297766558109916281376731684824532123818348922782341643908379987690048491981745214382514368,568963797382029457185363060870035867926761681114758746183619922040986260355763883691680658155480018952385,69145754592773394393844153303490874142145001886262084741830831534415986799983845928222542148373166702264198471875,4640544229083613867457790336774466772384633655451571060009958452703414803610406422892903810497658955625541457822114488516,4640544229083613867457790336774466772384670708920127001192493995246978083163939917151861948437316953487125208339035824325,7339764534965310481188796351646544427727265498390987175387555347113326010650728948452677015651494651303665862,76360514105272758267000447322452508273482232327747784109191143901856354060599313857393894032086400003122244198599,69145754588289803814379577232280237628606032841273193322937766709634157159727376993456495404971382311291512266952,9101175952356189843931017503942577845637094619226695230456415863851636722977754541991220206679362473941901513,4640544229083613874177571375989075157038053622713683299716233236765086711419480168435881912287941635748979815931191599306,8440643870641012066172188307506989491364607116284969934552733912422509231521121014914060043187190429013614795,69145754588289803814379577232340983084956642815921962050069564955020265867706714491435272540637306820721096368332,561516770812700604422663592947865210880901964094389213190657405766297610476471381198919790319635139726014806562545869,15386816557235698162646047877023069365065959987338119471088170415661054750055174209744687763398867,53062934981452133112394833893445049683931005558798050537891550641144479266515759630670947466435327576169146065111,5417240275477960293729765592622394247305849555047806647557747570521675955295515911760380726280147079116610481076591239388,661284212544558439149441208604313472113711526355835129253991519035834893585985673505987547624730761446137751842955485,2562385144524194565073520951429024765730487830678367496022043373740625707179609901534634686999716271032995346566088859874,2052702877929124645903210152585007542149351,30506001937268728167679700815880424,74556796699002082770026141296207507484283156883253300937724577752494755259233658020001310882714337838315214053609,42090544034732784271695180545245267095651865524072668049903980154346386581029829277989334055841818869871199494378,346301294923177932366877858339209978100,36997412991305459100454209546625293,212690516010925636151815924593944469787,69296098016288520771030830708254824264962751222594947799533089872008380688523296510814654791418772811128359723420,23853292332503390064619897254683037,24015403004543193477223894873186736,24015403004543193477223899436589489,661284212544558439149441208604313472113711526355835129253991739730159286192547138889578503259338137001989877159535029,1032623221561869611269199152215379927291444901851745499497729261167130167293269124061045256341152956785085,343610791872621557239770770623390917054,4650521555840157143187634386132467574778880558194371738785216399027865166194984076548239862997220714070455184890550919679]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2681178998327103516360216629673576423726193568819718637034772236851899744716486208927351984704707377796971156634896656357267393430495226836401282079115526517846887122511382824256309427902128622515155491323605645185160069706557363748576896173287048357300283613003576408877166802002949084362476022145473147230483927327014399748842916938290870462725629741177867000986033149643014714712833855842021925185272505564623507054782591575675971922731914548227140419906857556212593963321455123067256462195485401237809346681343796928897445664435054370679700514393420108400856370152587144476475924561751125844835424178520416786185090460948458139100205159484797080254354814279375921922025405731535026582981990252762150839750133643987234855530184208529983030905418801789298361440994982059597090136722040727609455590404440652672022472359118675482477310725406258527614902482332871016855312684049689419578710167712263538765342127134974002876226764670965048614748548565846460914084262385408662700472665324052802786181116034223039041498019041083874039358835090435007145144026974520731206771162653579526367126527293906647695489333161272366752691485730624827436468506186804218371923656126898249689110074672474646903958808582228903278157778030412065827452526764030773441237223116253711038718553822093723599578479450252221135949688685854913043697266531447010727832905924214039154970586341023998988853356914914616200232535406305109233581073512423828502029123550214394665533243251281708279332684136916525951066033231461865756727232446987323076295014931885904263278185499793823790898369218603119532191092735535968066089668362664955964570474125699471263186921134978891019998044391294332248108269203004801372557477589916160324404978413140593320746824965463196157071209879027952618636052974221255725878812448063349888084982815407197567206288461439408237644624245662580235355786794042488284509884497342150718898317692306830007805703808762787779844476474140298163522760953704697183906134034175145254532045067108176046175149876910219267558269881458351716530367024278727158609376056198640943198993908080575463974043537614512690369819536559650416039960891771601433591995381761716385777858865683851204331102738205151134211427583504225939107730632193168408111098811013311526587676837705156475830903828142736098307047955329317427963539546322699174413089678257398943858563678191883623945350855693758542246980982699737176705524981129713621885269929846678857729807653350378820172400641714463679462500001003915635176514155927433171298709821769027524304762174894108690846845650535399185704425830594475658614362163956626429481249610774339749235471736389027322881117942416709113696890149702954514233315829627482387690566860529721453303835448411152310400523062733343271280465790480962718853716334673984995899450719174323663024305427478478279091113156857688966381929841860122593874201996941155407527808432872259770345814764032959352759606721312308678735948115689529448646472069228598587697097442740378176241290741437796001384262043858613308928007322647009954145)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [42090544034732784271695180545245267092031816690298380101824481589277107161463291916064092589097286011638207586845,15387285077003681827622637212137125917563075320734596811541658452876992075777073178858353305166403,363544840902404986930705996781560059527841035047458735416374845662925170903720398752757521460241003561204307610064606634136674884,30506011840789780320482649636119112,5376637732640971325651419789872412054850243223011670159463320354051488150508531293986552878938362818059716833272704115273,116933333969616434252208668891460359412122296525431,5279133648366686291943709844106,8458991859568465378854379625317553068193833830856961542931398245207806015613177388002533360922080559147098879,1032591779732478683942063507116629886882786088146069295466024724374976000434197792382718421609616255329039,348271771580987055188166378730661356304,50910300852651720942110450375406059881244180367336431202448740501357175609,2341268975356205881830385299460412090524474,1032591779732478683942063507116629886882786088146069295466024501356621022167823972050258544752776102126420,42597625844085420423870014295221089,1405516033093902318120247371259988796691668832316148018573499095312923518847043647311052449200280865174380362565295967289098996338909431921222531,567673334280918600413623949389498118290208249578418537474980070677653811193034632169087993602582590538140963722863517,1032591779732478683942063507116629886882786088146069295466024501356621022167823972050258544752777981174730,69296061313584868383648411185749436233749550841091088234146860739803167026479259231138267194666796146006547342335]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1893850345553947264370622159415187970775001300281242777151713587975345700528961369988170106960997155326191622324408596009210769688044327769893367752122202614735481367419195624390234397395002961804633986277806335243954347766009893448051569934617211410018029162987167328151738961427273826808934201581649334728365020977952263093723743631534023864474083858560665924964852230875178930670003312254357040857307140812622768585063478813065697824524449482449005119370844960536904054811896492388003997453319144706624937807489177425800750609876894732358015155322178250483241682123989675478485705926326843563342717546284793779395578419304770326497153812297909882702735250612445741491278671114776967421017318792021039529293722473598513681580321902064129793908778796537264977624340880416521229502393798414960927465502260514620668543592796743919843700736088998278481190702440317111008929371094889399903086436783108752855859735003920880772694190502691122229869313374917397789827487775034657044856177144136313116113246422190159853545620101374852821236127375675469654471315167588129037362311814946003964916188300843392118682161054855316712238206556998184711281004270732597694794650586878314712281384998071794022224955651169225647790341253213755345489056856066708903026200220048639023418878745876103876126542277932346810016373715612354929744441648209116990644694364350809507690760606499667931543479331245527806196483386007504800481476830838353503683228253361610626192597331120395817375946411055310200989775624314660085332978653041778709697724599956926614236138302143339397215099742676645916389626292117275373662251513410064268582936968242111308851248147156029213318590239265552726995716335497140153166172291130471828782252584701952296229123990422041929066937701501991034805012876566837272487066794519630655732649238429713416682132201063529034129458158091969164929357709896431807966077332734867206482104802431077530481466695748472188988845422769045663679268353554227862114199282003721241584386981913843607958600420419510021169913715786145126811802152282555479283933203856585982558942842864738103720466804097823805790424346708935494665542510885636823105355123344810160497197005746099063009512995285168580245216193062896052513341931998369235945366602821810917302699254977524948042835427238589944813134719244151212697585890902353443605743675110535369772622255007827226563347393477735144987047443843223752130974287972955614563529891100661881706628459202715494564402838628483169339976218734923405850293660902153165341919287181476480835556475868277255201995183340637082442130522001009878299942434905509983278382175109002049367453599423119661163240352918532646560351139496447445988140934410829932956536469414558340641443538723469408933763896200781044141368196485349891592024648127112097331949080991848188748739310773977260868064175524267149294204497698205)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [343615741612568160409747186292697932901,40242687687381390649757184340436071,36997412993723310739679069849527403,303082807244587407241656753489784874136,29856974723800044570458016686974164,30506011848043777960028193713595605,160784627706615053042306989768226414787526609478877,9101171472046419716934094388933805650146532143972011071482498444936096164920022991716299165162082742780929251,2814900152450046574232880324222248418616548,25962742118342052648240021454496998,116933333969617100732574493059120497116948065428711,311559842698841707422718158931676927744388387960310769478172496218531020271545434212470727811589397649595214646584553,156867321842132405853503949265734345969,4660951428153585313262494619776610815962569494112644523864473089237823578798332121878485588123749067526350067,4660951428153585313268462862863945547992634878489513903355473558498674073683777924316030328132452944009340148,4660951428153585313268462498613528255668434081090406373945678563047391751407617689601203502087899468032746741,4660951428153585313268462862908409710259764297532165161598809715114329747795383900907182040391491585791075574,4660955911744164777841550073329133323229377339588733424568590002690766970376607980693446831602245331616638199,69453588567981377486204559929982078516387287078932715378675698493188621087514997868643271529229034744,69453655358316969541334355595153612916545654887830086517019204247289919318652147950664818808640873721,4660955911744164777841550073329133322787584688616216024901393614232660849357103890791125256334971161997845754,4660955911744164777844534012792056204907646401147748208185332507753100609773352651243635925576085004032779515,563979396199995419810574581554810698443558961560060392367421419438607798894901292759816322411289764152945683583837436,563979396199995419810574581554810698480612430116001574902963963001887352428395551717954262069287625736696200505173245,4660951428153585313268462802155542665938601412256329315120507725923460353304417885196892523791694031346574590,563979396200002139591613796163195351863526223672300098642205481110515607968646835737918112693969887591303792660948223,568963797548903444367412795309549233247956145695399198406983478633047515496921216391767741927902492599552,4660951428153585313268462862900999016548576061025056446918753112032168332641915863974028189716203460930675969,82522998080121279546621330020627713189847690818201318906506287598204548552868568529573888531247079260657260012806,684648040176453510484234486604036444346966366183755617916061507228402016111215041941435365450642094608656002476778760,196739779833645886687998519554444141833,135891329264001663277303325707962404114752023806287307293317291568438569194711672915694241070213866763,568963797382029457186091658043638761775431071740852573073296304304524320936748189227104742020200894932237,6917760789623137323070308943421712749738291293088982645149586751710502870539359031754423861911472743861298449,19472896006714202263328637526123795,5527943899060458343081738884563517682266344237394233330465725115779617054998910495536675329617460374252416829129029166357,676028400272396080477700412419751129680643423644914122188094113563539674863761535270068576777588431692521979817075991,4660951425692828103121424629366577345202611200074785646247067144272856766101952994997781366372038033469973785,30506001937269170889530869017257242,68544527687097241750813426873457949607734937139134315456397486802698887791612936852045795240666793368601642509596,42090544034732784271695180545245267092031816690298380101824481589277508596667565265257390873655622783368735859998,30506011845625926320794537317672223,38182514079275646285318150392607223476923820833536187010151101676726205311980557630201436438363827862110099055912,315254232103636854335303698882944262579949499677078737747915920412969499012950706616070139218730245707728329663161642,3723877190198438932060203427118,5138005863614841830040915593902010143070290123327438977273496287708951629898913014466425329198119255493682479,3308021213146746176318850147634,44715231907040337175859,30506011848043777617684252483953974,304684726525559599541822775,30506011848043777960028189687063864,290171713678002073629926713,30506001937268728167673103746114875,42090544034732784271695180545245267092031816690298380101824481588180980933467108569405006338369375414291955557694,45600675622578395653442,42269215117471162128203851665417539,20446451664059604868956127637316937,3723878398533656491556548158794,75272419469633458227869435810344814164524111340876,37970849813664483375029323817428302,27098557114181036642074975015216463,149835119494091162695800641123279902818253777950171912096928084400906843616548552929857992246507447632,1600772669791691761066077676355764833330513,76360477407054610537180026507304425251541562677675355783932005430102739300197622496560692958069221340569229436243,40242806535670381890522439967319380,344805736732530968753726919026649228017924642326924329794146153170378595806962553400565881254609490343011189530928471,47371563053654512608600,2941594590952405942802891416923,4720988349533279114104051131597103194284871337490541953469028106571819302363377271423735722760381233847840894101129110876,30506011848043778176200983613023581,1742442458415276322546730273846432054682975,6154885262410789754812506545413178521960051613177848866146,171958756270289061298206555880727568829261868899023745067324471769507882623762621522135600567316973910604708645262557719746946406,18418567331989838239479334831400302,14767376979867085314798589668500848,4660955911744164777845031335984001829282672364353243599142596230308690147244320097794748807515277211063133553,4660951425692828107195496156824734093293643159277424479016929623623393371067807232196458062987864601583003005,312791155557628853207324556147749794310471686271092568232798996299469822306642921314154535222723668710371697822377342,388071239078751689385289088,42090544034732784271695180545245267092031816690298380101824481589277508596667565508646306117475667870734945985923,875470296023511009631199057961418927071713886432060262220806366598,5890273409659585285868661182326377800261430177941592701715146951665161422051961226654299370163223802763388335,2052652361666616801837239256099342342268338,1829383148480671803170239914434259004478413487758095888186972525540799326016065823006810809782,304413576822332347332284862464052536759,68845141142178343740674300284425068001733845487147560836658097834489912232837874886927067044454036814369189373369,1372167394162275419104699506406095963334078,835967140690066842693339587155652469989094301820772304196784432575,348268039251119611297962568813996484032,1125555034958903081459006427133238878818365260646327749,353584464723875827563219733036420638151,233962301564946960096539601562290136520,172477532835062244841273566764274415806097544979914,3179084428597937832759425869259,42090544034732784271695180545245267092031816690298380101824481589277508596667565265257390873655622783371151779277,29089025011916815364135231419578737757170263060632215874411667140593629220966460139157985146402040570815673989236715073676750,197405935978098177416615471339745060304,2824648595312893696030530920666310475922838669942164109673645286845328182672594506930835781340045037626486193095329293778,3496096222969965023273751258580,187094333300667557924928237494284873444558085039575,23728684425434115670648450858329950713468233176,363527735625236163782347887187158508120042658401433539018472200093918941314419889205136695942797927372859346668250842774823347673,28559851261625537006045940329489884,3723878398533908756916214212061,74556796703484306618181277261371120232847441643163619565076529866202754109859499768668948216615752281606185919968,28559851264043388645290593989174753,167497332031996843532411393868174730723,1529978646076055321957495859084146369471974,1592496034794554051783409808401110114835668972166260199,25963197755236404044468907309573608,250574081778457597195904783995239507433,1110983392621605205558289099411110279238715995283272101148004177100283975465511761927672205917283416122858,153389335062258298398778376550892810040222884823186739114435000161301065954819318278641846097125942763,9101171472046152681887956701197204598605818980041548653064342087231614081288529496758546852889556690216789484,1219686991570862150468904830243320515012077,34888131550802225155689387042219502,25962752089563983933305315077924335,3723878398533656487157964776944,69446368038886221766263023827297426020522562505682024269897980176955184547691562814763981709948424632605108970993,10794834846150292915297037800674564365531325938,11240517578030162189033256883366650669918103027,4549891071638355204385110300131858758770992628,110356576607101797107680383093341082296983585302005,1592405421380752873125748561815830251067470930804254198,254552824888132255273134615422589413854232920190796016711056322636562277375313833183172066361558607207263608497283103483016357367,11738539833481723035294949222215319732775873570680491400929763865709221534110350866746725829063918075114561803933139541966689592693217073768194745848,8478221253777206430983370920053060143955761052508057673235043758246457120994765218484884894492153,373125928686189500687552479098627450440325704927571369586733989063659674389987247703427842022795286144509857945986554,1125543340671128423985212530465956086749541596939691516,25962742186043669632255315518957054,23139743208599668749066352938330590157409550340766771882454993500838602070841320331931305580717300373514148455758503759422975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1362775713771783878176630532712812328661846274986546298867047764110554830109095182722151220901843571774994641415963930184057201235807974964309159835677182210534394191220310353434751094565816258695651399108379471833572284300682042743116995134132756906625413849488919841209862072309412545743668727660859376649368343263264294567511437862797266796836983573525598865591078312115822202698781755220705750566451568075250583788195979111222565383901773263228967406427941890539154223221105633517815760677284106800309063247923139010438795257180606935207246724148024128392727198164205277418587168647429335472560039203167136170238110851169968999952476584424365070202468717553331379922458135584932391267762865088193816945366123666811579979374876789123159105163058703677737590045219061838471330152881835496075037325675266676267647111765997240028130212323803168204322815691158596555360197337082389308780943926181625099786001530534073194459146597728913504983115588501811247810677280986647134897295733660303756142347932364744119172823361135076646830926097957067758234656550969644254977427707511692868751422745134587977575705623363340539619322262231394946526844879996600341370871871166852162090243810437549581476521156554740097507705056540970173710750100583696629203661827578499122190237605651570819297870569177001194495451926530769404833552682514208534309729245676171479531200538763319012859140140531694653576288862884116076720669753685171421190875436077124349989781746482333499423284193270739709045921933021424155845881960238672565973327163812811175080077213764806497000207459810769140897807863544152978836984567369949337171410539857033940568744296516426850377286262938945836198592092404256191712865086754033049208875178226607612252393518312881889225613351427749563692044766618679275676698499774295988323906861024339151293477161902738694118805731429476534645386428702288099716410853679466291378506522555644154565821618823607105151507468091765047774479430575877992035259117680598063127033693429762370319093293785057713936402135402838895994337421517821655666999557540623249894447883722696930676655080867704804465868696866054733159605707569321293732045434556039330536991315003427429029430367196126848966982842617239137175660584221382061818370151832679019879519146955122999574095034491664559449061250901231091378185717023817038395528936839862517996871708812530179106197861409547975571881202443868507209035236109304618288979798263786687992260992833045817314162331602971631941690874570789321386171975860468278171904974944137187651572903961920028356668137193653828596194568096080937225680952612827549890254773226818938910780826602660559070332950620220133067221377867918904491073533084535647665016881967781990201045619690290485737811955811521914865672101484797286059184682135085612147133952991038252013089679575726052403074230521424791552197955046969962094835798166437148580438690641132213201220393179496708999296636991334728864351496551191155079604302145982757117116326772616333707497797925571546488379863986333250609389195382431518810213589195528134749357146847324911643865260940227242205463578934860098761919734559273825360582407208735153231794078719323720955094600200134140677600846093318301798092561708170958287718859730036462780389110490945964191796039377582834352447218914717609221943922852300478423891735145338159986658300684175703734246299096152108862009357728931827396683740806407653910656453016)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [40242806535669791162333527121765888,38133366580812942061629491401926145,43811946043037579180002533047444994,696978715322154366013312344543984573588996,37731373727515936760686371222659526242943067833547458535095422741310286862563145408359400896022537331472708249096,69453588510942876236231070188292792830185751011243687398613705892365043015056440480789176296491034123,5013505146741036048482100181146176924283503763096785089321297347777935902558994772682516531222748085191009456306625029649,364891909048585995331683781792820897298,160190797667983880637699320147354461716,227315350190570389196951915093632984598,37484279964356260222626800415057432,343615579006593158382684746884321715737,463026486646865280390901329151950212792917619929621724839728678235385132695900752866155762674695131324218825735513630,107070094093786744646081890695130835763606978691061906827191841,30506011840787714159041205748672034,344805736732530968753726919026649228017924642326924329794146153179358061866723620930009251536130175916792196234323491,233962301564954213651421284744607835684,464249380952911951409159495188493307689303742795791424056415383021946904601194410183753239688883240084600594658076199,16772077008469367557939073700011100747978516010,2824648595312893696030530920666310475922838669942164109703264770832324263691551703100578757331804250202391395293684934193,67492380610014564464690415092484424754800626050395456455065816022917089906252429192280535362327279923902053197363,568964344695332614481821772512482005071388916573112689743389022573870376726088989856048745290595668436536,56670296388592740950433076090113471357980053953921229859297949573417952378095118790621055892621638108747887912509,568963797081644032676788425335395685984547590489260152183486650754660822699745103017497117341262540809793,13045727517036986792203046685924415822942896730077643482690,135891329263989726730331319608897082085507380606761980750522483779911655082184526909594891979757561411,289788985546274739647263435732494722629,1592496034749919884308940558649428019412092296559896138,5138005863614841830040915593902010143070290123327438977273496287753553120295812001472667552380024399690049099,353595012795028115630153512276848649805,568964344695332614482975291452790721213139403948854169874384464446574024243753333433059100332087085999698,38182514099435811424479529596310436238632769214733286855589783113808698362871015164588030836877933193507176031828,14318020388172696730525442357800960131483149913,11196291815866810011968004041531986138970039898,13448069266456191310978372134929271543017318233516265489039588475887647519664109816393169496424711836481402080007056637077349292820244061,21905626349338176376777806958405214,52912628256158435574910473248097997166666915984560305915567114296795314104167740309163789550964204596171601192544,568963797548903444366987747535719476018008148642073763826085219446922166727170263785798702484934528968289,853697654552987751926442453164018433762986915185288778751678731565127601038449571849443943377749232340309177299417477125740449841117169627276898,233962301564954213651403263748223280751,8478221253777206438404920802215395777624254343920708197377300102178200977792024976087511197656733,4912451969686253803995791795870,35339273541604490807566324430217932508003237424806448085807211201796613795,30506011840789780032247877854733988,42512841755890364929399155574843045,21261984817069918953204614932809781889056970298556074770509991772905914370384442488070757441406186847420726016372257503717638701498607271,16950243382032016258489582540312572082906769067,1146381678099706278788385302693304250030662364500949795345621460888673343408236366686199577290684291023145428815870242376471829827213636027918005,902484651465188304646429282544358133599419358977763302491850322981212907065360128366020814210209504804104220941269267061055066243901776810059448,233962301555014424677034017337763702457,149835052699681498688001872380945779874743876900871809130894969836662840348011779018934510132373071548,24015403004543045903271312713066173,196739780002063761798353350045605308096,24015571418791378817272311907100353,25962752060549764190503218990458563,7405826668990339655455143555888901741899178205972399236807,28502225811452361162832354720013255841776448677577,27586176753566502289896292148356812,1592496034794521382681532068631805948381381938056865485,24015571433296865213048790492391119,312791306084509859344231935176429607711445141123861684237020832856618921060524897970491183089485991125002694435120872,25963197756447100751516811624720191,568964071288992016603691861913405141906255903599809930492950175732369468765000172495278413062666287425344,14274088619337862504664399796668290998189958980,4912455596463658589289255053126,289786876145964189709578563828674340679,332934945560228497552587461703873021380976212237010721138383481365943380191055,4660953671999422600017443732794614922496048362289642950598252955390671695495385060378964894985040157483312998,4660953671999622861049641389723956553707407213401174394557639309311420563395197107264832652839847641303066545,1408686809527020146678361870982452264528400880347173259011342898866922412107106783301714839577628861872837466797604762637884903761847,24015403000916268444427422236157880,30994037522091017821628415673837497,233962301564917945434038917296322029499,568964071288992016604420451681742410127895480927299244621086452744227543978387818930157251765429707319237,38182532481023097728443451245271912548616197071942486083715376591391776341455992211109654940963675381486275635189,94535371519146083955258451999341756179334800415534569011245610458934390306187940787357260285909422771213301846778782122506531533535976728575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 312776684063882865245494996419962664034139121008755030549795365015511771244925529855184846856945270293149492727029289207855047203745579782642173889171030426674233560289915360769238936174043796650874473876905029317552195560074167939137547399863327494785112702812060305425050141072754429783193346248593520250400454791918898372964083298015161580168970502298489024052528481482234650014114310720527006592966216576641576676362744599856331047211049921395274138238572719606878607824063899020668993353147394184744903511399889781431641233480025230241075938378325698760935593506019612414534225608754251536641563912488035368814460864882156141731045434547377092791355083985267730519690012438305357015934400063385707035048952930302602249468121129892830678999436276209820539404705880107014643773077186267342020684377291909605092818425800789838745919766321437979407342515373166387003814242912942421650201431283038882131685459492766519182323393424626641297622843411718183651884081494332801620804825023232563195372868517903340036789654386280699625222023295692542617354424701580523474212354229420889082271635151506891910545102922650549442077227888457950148189873089519144715138625017132144672378276217089759612905423225798057377670782567419684032940624183872487001631768605740849770596863132235236546682313567182371359878398305000414652166804692217704715115057455304205319089440920340943963768116838391360691801097956234519597389797736885936023946575271098085312298118380315508126814952981795658806983712463301458338197957189258777142225631619734540065152711189509851565118345542594731197908177252278736842543406169763360535977747005181795203686838215288246506487514563519978565378387339982519926208163839568501906321260021565521251677290141699325781061721323141766470934697311690545575807920661974935396429877786066750603899061598184475563696613162967243445328365669921635300070817262622360068917707396865085390855765538846963345627158250368628966859755866934531815335236183541706196477464232670030662163810210442681008565386976365608417978530550769879740656737302147767987727052201539814914318491491231492281212462726473473755909994433839092602239119534154696322855520892621822783327292733522229319596853530853588334155937842086216491772444300211996996282489790648280690215663877399432212987420295260769504531025423118329195611722134649591287743656592418311454044455839832132852566340241813029007441952397590903032435923717484953809698780449964070516564817322846923840442160043578761875049370492453073610720835356592976646690781484727851080193682705956106129043101758412144553251886177395207491903957870467602371149030880802096625034229715705322751082904339409903429008943658144178347628422865931986989648558701442532424195796617270829493255531852491475006852689538849342622895122726219841296954064530646770486853291961902762511240552255784657270427676722936704250953011516802531744696995066883653801693237413035037535932435185665579474988536281305168625915330350499921437702844243700542849507694965776220985073489712453314004011790553445760109087865778634805111882461123922)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [69453621983519533276906793418181446548815366324133208571909967372016492409938951183131745634501109849,244591987919674398055284683396248676443,4599945386648390446383494754396818204358626730701183919862974456278058470148984020626411944573095348511702323975801645148,4660953671999422600031369511959390410042205903955110874568487073586447899764744463206848957124264904842389707,38182532481019269939485514455358592278480908027266704638836600675341975989412172993783820327501068788332023097649,1512245826621905098001776599578865806917658604431310111533300528167523092345054723687498957858215014297628093154936216742236590044983329606969755,38633489355136008354926208225988730973494320858114417611509640068402639612974589274474640541760512674845025217019,324353467445975298223099933853084515006027528939145447353140858671035014831907074958611026147361404111590421834519566288632149956186360212376854168317436132106350733823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17557230232383340882156495322817068723142097788656788815273429477311829764563880070144070623166431420812895995361249358762708607242441561612925943665374646147937342915190840041544626459526577382850289790683125000444988750501411000352583137263931328355008878857503192889813586905557402960818686123009192326792113600734828744787247346999192067036126994963767646684030625784414940186813062894016503382509716997760339673922287005594475040793596214328257155014662647371415053794463134086374513269880349025857745164617651192225466824592855960342079962005857495123508687687540036701505296750940971172572119621706290443985233105024024404422732037361301991289001579891368644986792345072490543006969016752258526608926331575653112798714500327397381999316659518598883483512713730615244757722102442533438360000353037875454402170550028312242987547283032940266477829664815822542962635684679765214965035336326718260736189759605496705084582928341505027948070991938306973483140466878459919837220057922707584647677977738606033513705880492760272068337812499824447659157726874456445208248066463426545860409153102954612154744382778508991083274718578107651724685336011947174858955498879951877473016946752693490403110636935918904509730287279472489181999245051105786362881099056849433553521118987242331099393034860725399372807551584596519158427947248095939558307714394779322521940202623597008863436285949489531906392187172851631161151726943210168202855504854918557170859735464530030422590185435575183079169934629363527992951545230019640655989729512003358427345018453870383115537367213135658550077236761098557605230512807923129723860723525976910259700798928793369959982201063034696489843915124516129534806730171823723172310112668946805464639791508401678281422318218647069554890069270431794481590463794164979909576817599738539451566788264048958142013813146024686668712559993426815741111139186957200321326777708370151653063260643935694215373473080283733555368573208976540942792269448453444197279610594342876311793301706892038948851784342318726805012346498938235780955127980904301338096607170012592891460598085081130161796823696349042992351794218962697473486430231122589760526353875249059869944292915098917093513185532390723028413406223736539160145693663909123942816458804989934728750124330598100472035313310729098486244942240809763376529444608621653268260143562363234791389701429093376439255645631252525591356793837583060641832345822822283144023533106981048630863058137631984868555714613180618287105386007832265222922749345042781587008396799767255484535543206279835317536106747252444424705498662056662342946051818672576878604088488086029765088970253617031155588389638211167660207804807844244175293293083958453034742458054304990411804125415256204201152822547899351568308)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [265862394982954168886102676221156928427,285800814840509416167604680891240262614,162270744364844851616870377275884420448494181289939228107717134327678597341750200716321421771222067641083405093288650572708344511683834784728,8478225339785099276955304472348170606885193341967611469223352905100129079294235963392604533533657,13384316475412980849774339099418292261155123227738484985526201336456518848981027753810309761051611,965398616346925817395260434302707217450156161539584181598022998402486941588615423471859418045308951702499,25077583125955501778432529780944574721279337029273447824293644308008691059152073999998019413790435255488952319036296601786229454194977774,9024222758531987408215173538601664826705925816278201052159]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 21801814193551849312815359051433995011175280750465210751663854544823050637190463888338436723108455879692935423212745012315011395153604704030955121509684400438974789253802892387777696236648705796547403533181887511804232906547558281923204011934706283821367787486529225136324607375902306520055372916641402109900846975640912435433563300691285189875356515392982149794740441648646865167742014117455659086726764877280819422691303383842370826527089112720990888162046684281761255312571117665074604043206400934069546667826626112810506136343480352465433097575311609898409028341663986580410710578613429347452875433882491911243529201780976498447302435996614848657640126329690810314952510163641309335799564654010896970165064302055939644104144783874186111802651743173108828691368028452662122848356808818233581703182293742497792708186798631816021350804976258050532734197094693229687124749547436931951719455932423955064318205272716512819982672144926901345691837626333009252075010725670299522423156218871539618683910596694459476408155568018129593785372415589295476688254365605707397244785084300707865802122352126590029629634104315753699192446944713372301269790612545636685276331167567320820896098258292722908761531954512121038061315633070531350871951043669551373661578954734209033218114442440735334187094529329660221059918137045617903015559122600944436673374331531977818744272498151513906024484431713200128878445921037741308936682238126314753712672307795375866777950905834003264199280050376772727487050738751722969314960572936287184036021254172719554835766136173834330462587787653519213705571684585035525599892204847376895603236640244325164644686666955290582386250498031953080900747752352577570523053660233996288705392933524221392787833766672586037876076375196593464789191696034752786812611685314467849153673905857520857680447499046644314813478431796782134610252871486101634481907585817184351774494528316869262811132442861713623457901312031670575781945750124062616659615412397843250675181386492975114859872270514481288452771354253735063378946154996220688379229970094353835952330605360067064907171153032748854845062296299839673257470709478219647841358812547728041427467844729158674231176335977859487699916284631071241247735969042083263075371885374334345190851667503601224395834928759268007847237344879258670764801920551248511223683184044286065889573063383800030298928332348771329048954677058262868078990448137919284688951038925174828689900486311553409982837045824007642756297979112084891366666145194855474220964085529490279035351429802302034293270418953281876030129093914643456406674023261980842519267113033452832235856232511457286956802534772253175651941138503860531033897041123611362732343133560652691074636380391341637514878930717129189476193230296418804172257)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [233962301564917945138836955728106531882,5516518345920857878089835916454,30506001937267399659755852475968679,204715715834672573900997509266607877288,25962682735907564281258820534021289,74556796699002082770026141295843383046973346271960095412148410592441242970709936235112739282800033347194597780747,575683852328263663490748722425910467357036325670085100596381911533863428262470819275033884239727454956812,24487568622627189143082147351732081937617267982,344805736732530968753726919026649228017924642326924329794146153179361350423900696646830539710733893864346168124878283,875483959606678701881038528457922768588162967468163322073196572111,29856974733472189105285956805897681,4660951425692827915688250780347561459585413861288019093127336681419467255035063899781292278507792870035008979,4660951425692827915688250780347561459585413861288018872433012288277731453054985040214532785726388527857511892,4660951425692827915688250780347561459585413861288018749827375035238026339602607848718072724160877142684577237,4660951425692827915688250780347561459585413861288018872433012288277731453054985040214533081036443087689330134,568963797081644032676788425335395685984547590489260116263795445346402765265471388144724072602852000902615,4660951425692827915688250780347561459585413861288018872433012288277731447737829628541917439475060235424607704,568963797081644032676788425335395685984547590489260101297286991606203722950191577399839222662763093536217,69453588510942875082615774577074668699285594542146013574486526444043622235400550479224752219673963994,568963797081644032676788425335395685984547590489260143202193624629605353595790224770957542995821280210395,568963797081644032676788425335395685984547590489260101297286991606210369090150690102429175297380381208028,3046560694210987402954360281372932344645020409258812326180085581746728273062501239714695224793667097377907585735104507357,3046560694210987402954360281372932344645020409258812326180085581746728273062501239718683639046810034187772268283120692702,568963797081644032676788425335395685984547590489260116263795445346402765995717366874844472518832319213023,568963797081644032676788425335395685984547590489260116263795445346402765184361561606892119457127588802016,4660951425692827915688250780347561459585413861288018872433012288277731451061143046537159271518598512636964321,4660951425692827915688250780347561459585413861288018872433012288277731459037160058353971362557141170992033250,568963797081644032676788425335395685984547590489260116263795445346402765184341749728494041399779267816931,568963797081644032676788425335395685984547590489260113270640092092713588703224927724258778243976933780964,4660951425692827915688250780347561459585413861288018749827375035238026339602607848718071395959275037772590565,4660951425692827915688250780347561459585413861288018749827375035238020895084737113700238130326326871668665830,4660951425692827915688250780347561459585413861288018872433012288277731452390289912683658914391187104605515239,568963797081644032676788425335395685984547590489260143202193624629605352703324584500921251727353820851688,19898762944579702656258680673454117470132694270103095816186854280941412559263661694214346665989174031452054060642723158424519334151957993,2824648595312893696030530920666310475922838669942164109706556784332296167573503878213895261770828757802031644163650465258,42090544034732784271695180545245267092031816690298380101947087222145998701180308982808545745981688195604751166955,2384766726459776382552163388327496419386227033162832994312175844625045272504537976848667821559812602474563683925785597898729562680812,4660951425692827915688250780347561459585413861288019093127336681419467255034820510866048458300571518387727853,3712378257994409121698152885473481398094226351508423805832204718958445222670616829574388703028639773809068998958526868974,4660951425692827915688250780347561459585413861288018749827375035238026338937993850823195607868142249819876847,371894615992552173212202182784781780352175342927101114035654708500391731526549143467197491380105910568406546009665008,371894615992552173212202182784781780352175342927101114035654978225600907691584659320808159667832992977287457462660593,3046560694210987402954360281372932344645020409258812326180085581624122635809461567273667227423935745146555716090502163954,4660951425692827915688250780347561459585413861288018872433012288277731452390289912683658914391187107021434355,4660951425692827915688250780347561459585413861288018872433012288277731453054985040214531457524786422945525236,56670296388592740950433076090113471357980053953921229859297949573417952329091798199831189127954332304026198191605,48102813046633797335092250873025969882113564028990234724913721649141590381202652959807475869821962049746496499190,3228125138763973163164268291291781081286855200976797719482312357886098705635836993926228686393732405493765783485923044855,1552866987463835815881689001187657474953060800881373832019791045820689566248234858635058220085873607295430291132345306959162690874872,568963797081644032676788425335395685984547590489260113270640092092713588784344662618551014748186266938873,568963797081644032676788425335395685984547590489260107284329385585335235822061491332970049279685763902970,4660951425692827915688250780347561459585413861288018872433012288277731453054903910576118179044692738852367867,568963797081644032676788425335395685984547590489260143202193624629605352703324582083069612498095471439356,2040856853629099231167489897596840206757873726645083634094308640690265338104074169815796337564940516273388404868694103696084285107709,48102813046633797335092250873025969882113564015503678970957752109267918565806217189729261934396101168462680927742,4660951425692827915688250780347561459585413861288018872433012288277731451061061916898743041487380044325170687]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 96725326674547698169392016594888585842039492983236792257100342902031018397447676388536548086894955994983907140160608829533917514066704616168385435410512428737265601444047209379947519244898152114344213555413349833418107973488574505922977560929392428384253327163679736316360683403092090048992830684105711799519841933121531876623973008760664062718543644852096833911648635609565413251485009216194220443403992852432991288580303848932063808480257398934176350348909964588115597720032736783378587394661898302955077122175136158317967966428795227143309675856902039058204711054687873752109633972436629958845050658426869897323890477916178848743112467342529440550351425464887457370005393290289976798471787374982469652872766169489681040975576737239650596294961091887621100897761449897991333701080766821423382082096737118170178541999953006081832572475908955224477781806532666081307680495960086215450264218398352689991863325312576786315675594359332802166898890343297496695832460861671003701124949325425868280018235558570634146099500084469652412148459737644982969809872149320849397058247240332224015658311420038290841398235768526730599085181170844239417817319422932330554548861140560215299100398359221987342330920328380697649924147586977749537845125602908979113164213748047646438771301417212895319498006437827934975361686951799609048714904870423988480370856527062113002847773798002705806031646241696713879773556651216200273156001328747155616281825952804625128477798545640959087682829316026330602421326066039254539057851727619370513930284754173946916680489354444588524935952089499702783574554401647904301130035912888371602790808254750036832490294633947394147744123307410767561892919326616524256193960827794555002886519115115934481948209097065840913431347451619294862983152004779760234191898878172306814449394914491459134140174757133551236399288382661069477666097711236457471038101150976606743791111996704281645528677840959182278307697007127947875768251159448604830980254468516618130019107271408673190085055467262381454969640592180416401990460509047505277097251566747381527352225020924444940733427299112427806957953663298126386109098117519207529022188331454729690700429225520164630359085256522230334668561305099184338406312823193684955714852346974495065838041814409770981370884352196801598603317615269518569855482273064573037381667242309033510715466949364357585219236965105939308050441111877035307047065504596754524259251634576885928330320255339222780653624278043450301652894898954371505138512170997697626803912728135585554615329666907775772518908823865880541498699729103064299733404741826206344534763637374859928392016933766235700937001171390440322353954549104030607496813063825048243797703605013744884066419900200194437235101677793601263424090947208217161762512621821266907491037968786363975720566738112539765216890172665475079748630103225031882196370931158948546615896853231816687115523489410238230394986715357701247138841546191493997829238057177932662640809002173677499665312768989489872231692153519080648)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69453588510942875082615774577074668699285594542146013574486526444043622235400550479224752219405528580,42090544034732784271695180545245267092031816690298380101824481588180980933467108569405006338369429457486678699525,5069049236025876990304370316225555613841634427491750272215209239457294,69453588510942876296991347926325143951968695400762545779371916660118549998515583200434451497430920719,29856974740725743986936139547651600,2085296738012743045305209591707239184267252178940261169464003172451539436516022369686878662760274436341135860096933078150492635377177,5138005863614841830040915593902010143070290123327438977273496287753553120295162924740388371457922688180399643,233962301564954216012694591572492168738,31073342830132589419263744230676281217742743774357444516070725599803486060196062623716641632705811776373820346080226235756067,44045416305794837099736430918634799553333192482911601946390923499874587470659658066727730215948893815979631390907757666348580,4660951425692827915688250780347561460248035437055667677941014216797031629974517471297407229056814005937614375,69453588567986350900775357837918369326334267587533265953127088456806484805636941003032570645375462952,312791155337426094369326288016238374722959035200892548023113115962826607900465526450941093308973212307895296754560554,5871925420731664713756378280398677964125190919861288936869524715822128773155124481518860661697537120202239534,656327848222774820025808079818409674664336330934041767515424538550924738492602992551795469947623377057190324146908724,28502225811452361162832354720013255848373518446133,30505942508891959097928450569907766,25962603507745050016921226989841976,171958756179494517777058067530601028656038670916549910752874363120542517338422949092552593754406451112443241490498102775360106042,40242836246231619959596417774169659,1604408734238964923575778960157139717014373053010914881,76360514105272211220626408799788815417060815442836423879192869731977693092233121772394406900998357048476068589122,76360514105272210653242624695365646113399310723911394751052200716303426353504162572846901359736911923585384296003,69453588510942877511248333891940072114717689681948534744107502415928962734080642711767707034249702981,8478221258750621298246118945281442314073379477624438026187983588652734694027403478543724909276742,55467842586212538337753662024557330799963704488880170085495816595993461308233118676777775240781330728073847483977,4660951425692828107193009540642685160082866248037092207416186537379601439648032038820709188828136036838256300,14986318988000527522196981307116278343577952889396247076744878185677328613132960081491015537634990,122767925149701813674780746209850062749311514024049619290395112416438190997395586932906336444185947830,552897581975641058178153908095797689227456983281768083509704333127631623903143388318948854513368383388013028205244125,5138005863614841830040915593902010143070290123327438977288462795672118982077674436377996306792438510605414110,69453588510942877997004485272906598682668468904314933717940523527187055000216048571011855619115298757,4660951425692827944212722692139939814433208866804188116220905720382983308764047331680004276532342486617665483,1238701610349475435722435231733445881299720804412744600793354675350099242406888785605088612472556359888895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 20013076291050770038819012305758729377367546942001033726634871701138327247607026147353305940326620662980049576111072453722955320193521886249025168689033984017118653496659205957402867589353907978865405490472475653695744175648922731470158499704951767837284255436701547266967094079377522384236814637514689807364333859088133959362317762606715638744214824660109554444625823382739436662265131514362980696355777989709651982721905637827388477291817167622937240010332721877530870600580433371599332125806556940825448835119316931451311668384385976556471523447375528847253142036554307128436546727378902324306574060808694827324184824507411483524896485800794615045061718734927450190709911581565154369421603981595251515413027376496358959156144766499466293497364253989249005794489456949627371192489916976731322247824596928637731067058807709089592140562282457247020895974211253319157582740214275779352262141828050012385468074616237198537644345746091749822865885420399389769494054959160983449151878864825785347011875391947381535277344892678469557889272676837554596957019889066019689254791646044388501953634517735917750539401640654362442027772674303540017549270626075387574142931695089872237649032984816752668998271588725830887956180781118747959934945723363446590160783052062620269247914548087686671259973969645035536104240968061718042684601778780899986982242504440664066916467003499639180260057703489631717420829692433862212738668336412758720562404807540171102892374982334960115001659071933957255690800741760219530846418823037310852162621428491238678294790279307579555070077355744247317215749220988054007451137501192749396350444375214944662782461187726254080755792158444165184241912215485402155372688925998598792534313564682897411507997930006276011401017057916440343921328699384854656985165377607816992425587299707776636076925243134241517375724472072498275788375604758940384700281026595075859676196276032865436505838911102432233948240717035129826709346620179351622524261238755915943470951210351219647908617419324290624007521519708631773372726651392708256974648061006038157680430949184692470740959660095440980411049102944391120099415262413345719470724248797621861552637635194657085650293675441375734251186850500893469973588469485934650602571813855514706843383359501353202412651688268559709323467974360122856546417045449341645514370646046507123600755958874980104254932616127150319355565302624325764102559300675238178468704297340261468647615307531632569379997678562330081547788769923298680851270118679597565779301471317284522644886798656843902708870673139412353097669158727416283885899614492238517885205834287020820318478905705104128071006722610896534688352975064034491005866184447196082421226993513699480838879925452639833434895067490871057867771677754773758696287035792792738050241636079790907071864297528406161338720080880305036367195816498522712677845486309949448075509127345116307517811485289792044512884558)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [312791155337426094369326288016238374722959940268328443990974474472268601342594853778018854537481183339752371181957174,1633827694752561138888469128346958701017472521966166008125903042402778721238785499213204664375,29857420399139886651762124353089594,1366734840804053956537292051786639048028219,28559851265248772635984466669252668,34888101789465955160890588653891645,28559851264042208053661078337368126,394058244478024067769075719151828745274274316525488002866493207749767908402812133047635307979149438396750498185195583,5138005863614841830040915593902010143070290123327438977273496287619748649104871651538697062789221597669601344,3479275611749555806009808925782865945187954754,5376637732640971325651419789872412054850243223011670159471548278793284603352009035899429467727773542585825783015572353091,1592405421648405368327849680818911809573156627112079428,2332246036804215900374415359562191453559487294068923375087175944220741,254552824464446172522608592737700095735748556999543599788086324762149805736240299965174514488314570443889248664010953775483301958,41216391921714895419078755432706121,38182514079275646285318150392607223476923710351671449598585856288670313187438137047914999399254939346160209473667,4660951425692828058300663146035936133012324954458118519851228785361260246082103374232154806255765300713730181,29856964820279730287382827313311935,233962301564954217783582029248094810442,11182284813075422801493354476687762633632367669837679833420,371894615992552173212202182784781780352175342927101114035654708500391731526549143467197491366807136256822071974277454,30506011848043778158188784126800212,1307903432148279706714714098483541762008367168540398136813302049427592908619436650410916557164,3550906373525093615449428761382246750530235398107283669487835264291541413047844381296235251575115652701850532397663236461,32453905637567647569104328710435183,5376637732640971325651419789872412054850243223011670159463320354051512097213572530229382732706792218295984551424484815217,38483182627592176433738434212007695210600704800830009782872905164906538610314816128967358831830575343903006896498,4697654129344748099821585782509767434443509335580946831798940375781602621238317087368321098925701548478673267,38483182627592176433738432719795144959018851012581825495514404444181682754111127766422853075849344764211932279156,20991059121181031444031234838190355777533985755820791525028947872923759483840765168099597093096493605617401510458753313517955,9119512736544558808385955091846274589928700952430403662996185812009101088705633131710535629305078300616536453,74556796699002082770026141296268341867147724506223727704266055353269269466752591755386573247430418659583237140870,254546709696734862723068287521100792603630144256226180186807941745983976466780509705830854398593832057082301035074807208498803080,191466705921179926523144691559136896457561820639626,4660951425692827915688250780347561459585413861288018872433012288277731453054903910576116850716967854678323595,233962301564951795799655928293380370828,1666146766110373557631866005074333376033165,189558958430644020493370239402790219110481054795089579101769745934205796470978225099487787097332067714625011366776386921582145934,4536115777825301100790985240975,4660951425692827915688250780347561459585413861288018749827375035238075348239704933921972779704295891442708881,568963797081644032676788425335395685984547590489260143204020590993587311405647448703770976028294155186579,10544766659305177203909880124859981902607642170569716674964,69453588510942876054098450848419504194979088703498234240250187546452301873250829700059364324404212117,2099692603329782502996695101924,8478221253777206430983370920053060143955761052508057673235045752413038688758459478420317433606635,1034939117892725394407149770514289568353974737854987508939825732245241404631453298083745608178,17363000514100379571524840166896119,17200721430230537642048863770620409,103856218005269129738185042942944853111894204955563733014884863]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7764677913210415729386384178615558086696831848282242188485195893874974803371289571121642435983573756971268678794590502934849982183411983584493517800294519500978610091983443861214049248751447141127486630315966849250581388455907444419740916951086400722151498915264993645048579498577324854557714837000795283962588055478189806284111133982311180538627287656739530964320893303865245173490911646287192255639181583110364100876565678012668821523287338316552673404099460709005575915236260277628027829377199372363813721612721093986553758544526995496493554870921235504395718545148836985138542995752943068511735847874105785955138901329932967824573124690089083038057325223087763608972384222348792326586030535555885335934087272964443885503604451333099878030892994650401894987991434402245197959410756994470389792230275897550552416196901414882113932527006122981843176167541010749731877300642003473944145650885126371829638155332013105694175579822992174240252151408821398085554930507860027662312106750276664573872098883839251827923712892757460372786232660919682508839932970089398924702654213634745215553060452977133566758054037859049888222329920074035016181675320269027544534668972614931361046829789937081638107157959687889950415493375861465155897305313679117774066926011655857955332522056114412982339024609644015447067034886013433848847307001276356971520432397944874629956180048411735096594193643215979187373258111045656583223140237358730301052028863977554255611974308881424811804879508161688705321443680868555295538766021594942658185910304283073456355298926842793739338193289122359396837525419983444773996867897376765026009100426941010681793559802286129367754066953306659696949343065005985201197636548401018684833537777095304069824916795457228717350179416668270882089152042198307940680584844764977787140568419221459020946342490323497011886980700697271205074073024307803648059926398482740375787010182718517077268396219132339274860409817886560602526200794340066261813031124401507986508683685338265907169877280065501360772103974638520373482390608698605441027784661404038270521011628138495003212157299974560384025332602471780097138610697837681515831485666627376148774260160295971091675119678976742141928895497908798816584834561469398350144258610086039248351071481131467713012797802636531121999314072392466038677348963800088788020260267145292275606862231118607947466045431472151202385455963935050473100238425277402112133054257608080015024054423112308992360826320336945525236485998914681779820653786341936392671456218761779442084287032837411408318909851230830600158470780358006053763578014604710290563719055911721341165022930786190009608722101351148765013184783636634817588119238932346548445907325022216905777802637170426618188166765673474166383522229585270317017402958696678862673393529055650744426186951565716108181891587466075434270552090092350125873480733729597490284376334775341991676670806617929330807527409443590578737905285814218369385802074942508873304493041440466048393497429187248623309321442013351173)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [568963797081644032676788425335395685984547590489260101297286991606210369333559417223023876877217951756830,4660951425692827915688250780347561459585413861288019093112370172965727062639456516267549319159743210720441199,10055266896297555150937997584629857226517958066415966541601459084958306525010472972443084829815854938837857138,2562385144975188253885250592233934157216130087424104977912183852133693023203468215079326194365455719567582873639631041395,38182514079275646285318150392607223476923820833536187010151101673437648183916136037520998302584741703857270272884,4660951425692827915688250780347561459585427347843772828387585653495806663075862459165901833555085725184144245,70273907754916987277656158458236110862269815913642877607410447496247916545789124213010004803779146614,568963797682410783748587556219140461529472188090836593945156157100024602832360002735498201425676091896695,568963797682467820755924684687357219985179423205968737267343519818113819533066772602759526647359724434296,70273907754908035277253341571381648873582293744694503820662626239140105088552058072911983144140387193,625545331550389954319671926292484710264386658277397979065442909092843182508663127625802013322584762618954859044516730,568963797682467820755924921829555978008747650679346035060178803315042414764941925411891574853449227023227,69453588576129521391349800003094533108027742166132664502760675497350324990282685635162777107378058108,69453588543536945769998022622799402093477691589309170204105695487172077800612584838949389808443700093,76360477402573207208440232951180673563891993643485389134569982820464864000465293192810472435715796294884143510398,568963797081644032676788425335395685984547590489260101297286991606210369658087874401764796626182571406207,568963797081644032676788425335395685984547590489260101297286991606210369090180405499518114832050129318784,9761699073450825997448330518831017415716165141490693722788341783936690541844364320727039162159917760323367809,77713237930246286672322822237345931123266169592139775901080496918799972577069182128058580522212124596147547386754,80569065710899267877436430643041764948554999571612292863860562740183138751608545995310438504248003339034380317571,79967838809709166571096723610263694669546824839091762976959496251470893241179206233783731560661502551058204963716,9853439018090428857912763354643100893348027741057424967677978940997826872751967263693116753744585301843620741,9706655106667064281169670817343767329137047581750654975758773255277063808682304235976635566345537257904124806,9633263150955381992798124548694100547031557502097269979799170412416682276647472722118394972646013235934376839,9780047062378746569541217085993434111242537661404039971718376098137445340717135749834876160045061279873872776,9486479239532017416055032011394766982820577342790499987879964726695919212577809694401913785246965191994880905,9559871195243699704426578280044433764926067422443884983839567569556300744612641208260154378946489213964628874,38182514079275646285318150392607223476923710378634691694126988488583730542320503656687758698433744885773934637963,1191613656427102782891641909036989430629414690123375698576349603348914726086399666266464526282857530897292,38182514079275646285318150392607223476923710351671450201261251523461229996107121209607443079240295881035955155853,8478221253777206534743939047662470370035313871149412996030021587931121922246836555403362178282382,69453588510942875082615774577074668699285594542146008459141478467554976715382076041352184444997448591,69453588510942875082615774577074668699285594542146008459141478467554976715382076041352184444997448592,625545331550389954319671926292484649555983776223364512832258320857877349933449407246441974203446958278195946381751185,655096535529137492550424359815280186732927589081839722307252364958488532590575396190353708428071487803680275772322706,69453588510942875082615774577074668699285594591191860115904751951669525923497159454325552317867340691,4660951425692828103118937952224130279870175668618849485511771361990110477482709892103980342965576044178944916,74556796699002082770026141295843383046973346271960095412148410592441242970709936235112739282800033347194597782421,568963797081644032676788425335395685984547590489260101297286991606210369820426379393492514431744719565718,4660951425692827915688250780347561459585413861288019093112370172965727062639618854772541046787472382274679703,79967838809709166571096723610263694669546824839091762976959517206116083085313315831158507981421458216351046939544,69453588510942875082615774577074668699285594591191860115904751951669525923497159454235475927273419673,568963797081644032676788425335395685984547590489260101297286991606210369333559417223023876877217951757211,6752628889271852174214933504194679349391071875701908888426663736779746888771461534088859999494266547395998620,8478221257755974825426545660970677817779737797423525724593288153771806740241084484518658158211997,69453588510942875082615774577074668699285594542146012112984889113140704150557961534428330740498412446,4660951425692827915688250780347561459585427347843772828417517938715815301354443403607398377926095540540519327,568963797081644032676788425335395685984547590489260101297286991606210368603372859613903641422504139010976,69453588510942875082615774577074668699285594542146008459141478467554976715382076041262108054403527585,4660951425692827915688250780347561459585413861288018749827375035238075343586757881852052396704170056460907426,69453588510942875082615774577074668699285594542146008459141478467554976695575035412786100046611461027,44375944290189961399212388572651185073247394824393742555965844738027214515920396185466057944007060467328884121399837981782948,360143129065030090955714080810030720396121226485394466644314609438935193435555246148860192503369275276502432455910706421719741349,568963797081644032676788425335395685984549236797335550340281451842749836801232921257997086370130169017254,189059384791186445414461791762006485366338589484678570278883845950982068161669006009995687778030387562536299403828743894555948715705588888487,312791155337426094369326288016238374722959035200892520048531256121946989912437140641226668688968859467120193055077288,68845141137692292404003648262933231646006359907179876471391492699868857713417778325559638645792491713815960990633,568963797081644046106458610692490290476068222489145595591138097748675139267411903219234860317934985786282,5366550819054694338973076355606775289716142810663498441045202539329402356198474497143962346182100130574464079627699729323,2562385144524194565073520951429024765730480416365711483794354830770576781166178993767369616997440698885349285472256504748,5376637732640971325651419789872412054850243223011670159463320354100528007816641156314105572360104530415029830629682426797,2562385144524194565073520951429024765730480416365711483794355634239598912122818402079318705792335148720690697240498516910,171958756179494517777058067530601028656039168482634768833460569875683678177617372998462178816412168393883903119921107708669965231,4660951425692827915688250780347561459585427347843772828402552161949546855472037670920382901899011652468192176,38182514079275646285318150392607223476923820833536187010273707310690687840026933492645430300281988684218282128305,9780047062378746569541217085993434111242537661404039971718376098137445340717135749834877193206853393119818675,189558958430644020493370239402790219110481054795089579103978399148033394317411481766528811031762109659486741805967381646324904884,4660951425692827915688250780347561459585413861288018872433012288277731459036267592706447476038130368652620725,69453588510942875082615774577074668699285594542146008459141478467554976764899677612767395440962417590,4660951425692827915688250780347561459585427347843772828387585653495806663075618991022495499245660764624761783,568963797081644032676788425335395685984547590489260143202193624629605354326105528143573072127771149448120,80118145535006691897681650368458212239298868522221895448660221991079679991760198410973989377813871527504820417465,20991059103942201877082283634106570880864095570867909027450483779363100261034303809570510054334366825137077349439742234702778,568963797081644032676788425335395685984547590489260101297286991606210368603372859613165735615362622403515,312791155337426094369326288016238374722959035200892515111615383768619692246990518034042196078696519544519559198389180,463026485435891285352064531083822712741801115389844669557869879776170144588972971819031891337651937975290365980292029,3793132669693919606843718778158725734587737277143242738778164746069761481957527175734032527296052589331259624293138543550,656327848222774820025808079818409674664336330934041767513616733251133374432558396165947574742674281210180221142152127,31073342830132589419263744230676281217742743774358349583506631440692114958037145991842585453754171730199601603482272319779776,4660951425692827915688250780347561459585427347843772828387585653495806663075375602107251679146530202080883649,625545331550389954319671926292484710301440126833339161600985624295623313021709522718806993815211189501487060529296322,2562385144524194565073520951429024765730480416365711686008767589880913732128302540496051664110336261176264687762867860419,453161253772615786587494279302044165981893925320704308133816371370634604064858110191764922573650056677446099226702788,38182514110632894597074259930099857115532487588353600181606547419997078186151101567853888862784977364817834783686,69453588510942877875498751184264272912116797211358329739558784738205122968795469537812260510226297799,7358112523893231053290137413827927496170279508294503049471218145541125975050767189367797555013383961167639539,18217804213789270113482057594882324325864886875094118629831144491927782801844081696860243248206818277513788292728969043053191326859375615]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17907226283160863782496521469491979207890666783142552370571442107898936401972186405802095921599461728892791505072658530822118378026609640743126983352463493073495092597158601823046634347337276229929533006460208572819467905279381408814675695765661531720608876628917156245232779165043671333805611120608262903927776866827753828706343160778931141290401222000689442680395581282182326422325566636335494875873003940685747327536415128505292490883234545310111664643613778582956317529810899363666496293154535508151123883241473790097388697278087661276395587021254229596306319474554063152739146596722927836875038976110763983782479051153047948607194736124600449002730395804450577869411819788365912029678204815818896297352688683940279129316849267156062442448608032715172496001340819285377170377389349244368511997376082235719379941834304762817154949871201129034299930151303742052188169404059112222137905489272977876718082334303602468924997011790104836661864772949140586725805405015865653669332875057454547898220162443859796233810182935841786526014188362873886151238436792237940808808996167682437030220124578961116017381840096847886127678895391368630901599988939583361305189431087914457086399097932834935070748317777654981999125310188471152591273579116367046115286498285804634678323289163830750546736211101427580289229108435419534251155552243497711161410301291642134916306034833450400805800057158547940856029788077483904046432780045913302249933464390623162845929007498378043462482529931689941974647048909999422561380497908660503024530753486479731395021567919501781171579537789481504266640152230705335097143008609886585959649246262381945271363788047901355077031569302144624619908720408905494430212880681624937158817707823200381040270943387722193354392094680660508233640473944157150004779768120090184989094350198676286663474252925908716238795093582378409148175495537974586045404908741530097537679430193426256323573020799671922663583795932208982511569580348055511649064298583214762250990208959329831567911368846726683940097562487542005427985841669675158175627366679406161529704637740298661767354992719504388951781985898903383340640026980124207204842920776703526768132086162956446125057308697889917549296592120707875371592512575556385473535267862465624169217887058440750142611506034335449251275654755935575709521407886585461502569779186936079026025541156231391732651544598926182622048009920038608578490169369407141332209784969933846164435427869376474340831713906953098161003644040914224541085810242994262935093150621794994582348978073467339267141689722843368348017866243253870594926942949492141103756074831104755521248054742981647806088618789024795195143190417307375524369276042685521304902175720205345446602436680358115481434316161247027260567453692240146421471939365200004415653256762331895912223342118367543878491579223648439174852256801636109602207212824416424951686040651610685520926400277345476890593225372601047832338938632204807289639629242208009329657155675773928419273033049742923862915643438678058846309180039670519070550611377332228892753864050224202688248397888555141701332288956504640062543742441932967241719762572670124408280382080700626359102800704951587723536535076630170856)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3560993287111113723549601622057794330712168838333689812933139540565166567546128785230732119048830079108307840092220798073,40242836246231324289216501672096911,4660951425692827915688250780347561459585413861288018872433012288277731453054903910576116850843090634477253847,69453588510942875082615774577074668699285594542146008459141478467554976725285596355617212245680960731,2562385144524194567316546769955013809730410746574548071769063055994049299682040934166648560746712320430963180325801407713,81849756760457481378998528104144786629974752769250,30506001937266366642092126008816868,42090544034732784271695180545245267092031816690298380101824481589277508596667565265257390873655622783368467428582,5406898473399802285686450092669322350252544462771387622528989019845374742380078525527229846597112807312498650287335126247,568963797081644032676788425335395685984547590489260116263795445346402765184361561606891957307747109811433,2085219568735032268920744524543129546012856719851096699297034657358750118002668135971678868203444671145216529232015658266162762986731,38182514079275646285318150392607223476923710351671449598585856288669911774024563496678633834774667126453370467564,38182514079275647453497180693509664497323543863835009357763939908674203310746448766834184161245823432357320963334,4660951425692828054226591193396612163405747727070597193804877970186972482594553362630277406645060077837464839,38182514079275647453623477919417420755707037465825086837817971421939531670991124082329680830294316528355122459912,35534320707622039817367000723184310631326839781779309436631966110207677119600178030569082999379220238241721173274280144778505,568963797081644034169486679866217178257533052487579427271061075172807167577562628617645699092454328874250,291097155236839751686992802707201157234676931491402384619829707461777537606720518833582122797273364357760501011934843378893698315,38182514079275647420224236051437186885249601958664922509218095639392840905560965274715245039374647893772139083020,308697109349903941006204450324183959312946497431875669130300035832627817671460390818618686109428408264434589297559049755441607949,4660951425692828054226591314872703477203320551593432980088193096589388664978996119006124747590183727329817870,291097155236826205293026675287440894894685013545781005869888777886136111207214250060340350654798896990045579125781246473438082319,646477346673676200222738319793373771213066396116425405846629659900071943989689537366350745301910529841793942295786770,627197981398296121831166454333741472542760024820244015780456089797332598767654817214776917079130797880624,1674864454005151669703289752204557107183483313538449221215379479050666558438705127168136791695720097199988028418849201828203916801335,4660951429520617016235960968141237391647016529288513108593517427623876809139646439817376185081847241387390265,55317535860915013011168735266362813230211660805750037613991256270829419441510999779129527322261616836878088123794,8478221253777206675547119560238964005097631641713543480874228697572375052943698829834334024873364,20991059107636742175827976133457764528809335571188898169768397180387497899504168808398491977261798917721141552586007423071641,312791155337426102025738516815075965256733776816290958477340304638314187599118963198354636489319998680156796614718896,43301728340907911775227899535947942736654389065026914035064295583476031806180385851399366185459064566193102727909720543311295,312791155337426102025738516815075965256733776816290958477139388292039038134621387391754177425173312128653660061283776,16588297029294345973366871658672620433059180011273464140446763748189848437651988578844752891459009,45367528243375334297716423793489721708804725548665969061138382310507521061573868674442049331039963085808496972135083005818306,9119519460973605974207248407884489957808162660853516677110917012117189003833883162710007095807214298597537267,38182514079275646285318150392607223476923820833536187010273707310691223079694421927426213008099281923266779919861,568963797081644032676788425335395685984549236797335550347224298369158506885633791861887103797475460363772,104583280898639613414294561060637002286797428080142198191881985255431310732235827290350152783558983679740764614274267291637175425533776868863]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 44700322237462031890760718972096358900488193922152441181636775905757378429240571963673197547608844298175254821004784981667923135648058525992966069754208105515900610771377693910679473889153602467182798556626293672802926782946105252706562705138088045619189100049984671593886192276201120574630948197605858263980390546993601684986457235143632783821517151858461546667700978117194742984776451606126430034711317007572257024359278721381097821085775439049805374321063217613529711224500569042987063896467134385104117329322705114013141786580440040397128078478788516767806953073266185566281566024001555431838867404274249739913987274558704192273374450632760802483355415018210652692113192931833223301943347824479969522875501866235848677822458612497207196392471857487399564525920266923452388829916486279449049676275610204402197110954796833699302020575099053228308729884860053301942006048186551559088725884481915418929988481348453749349732278413043021903834346001587187100385208393041362023225812277220527159559261145260894875251955052726671449780276333083256289718471575759749117706434547461556254251932311854366246502221277672252225508284397165759473260184318459891224304532571240616803585976966804927314332478440239620434703313775494151169314978015432720000019913414042351310273113198374534682757718437894617176187651775575234933732288826301747370298671762453563025452562613559511652106330151854234464822088533734297227092787755717904892223300926788915442580401584368219541066511761098730811500356374141672237588016778665005916611186484297991462657448218831269750025730563024962790981869706301200028304188172427911092844743058177953154659580713774852267813898692395577858048673967647557272373793571995915592916834861235366402865815987629436844297414730243962214182260426806556035741975234176934060565746725284060837358521661541999111274996158326755565622542196981147370780610868757206121348075782713939224157673507050575082601073261566470547316520128331198411390845493919684689832329995909436053068630015344379487815580070037613381885194366770562161885970766644221196924483078750875986459590111088569416376315759117303167363076389335709090283952138970089612946001355058290654251564731457267370349237733568400912719908482498019874563743959612766077247497230196594280275086918526898887244181615161230546389503280883107244081911768435800092147490493916994810089794949995244093994337794452277429299217884950405887351589969934243120391764727102197715078827565258890287483799613259853095177434303604611313996851791696948918093547263786244103916741812658006447904858002216710135597217820987491898932210802577720685887931560930488402876742655730718708586783566301931178966608541091185245919014502776600424537748549655908091496919993473001492827725577559105002745560182143504245051523840162554509103625431062432332988616898562992324314288092101398475867024662786007841889861538651372436017205790628934877871873900)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [13720489607210202478209349650059731822047095304507473586281241345325552598956380295651551126583772608803734279537791413807414198132651566,6477409055353043592821634996758428916495484077001715153536248169821711608740546779451587897805534998885938826,38182514079275647453493106621556995525151006945491660911627543003213752296721518348777946537141510876299809371788,38182514110632894597004993246388034833407209377240196223234049057416538868207084314256337377434712339253657974417,454392566466253114062877999305173653913302667172906353340381729554378435037045708200406963312686808910107503333848953,312791155392479034898101878934806415675797129812512814686545880387413699076904722044077423632054551263370421771286394,4660951425692828103118935888049498537413217786719997710115672821237539507057647263485097813748794112002340731,4697654129345215404042099096664299932608846287893752568095217014175186231041745038891412312644481776250632060,38483182627596004589929172087684620939337018663615856103149524665520097470841742018952798160697676705375407159165,38182514110635902467477313016208920092192164407261610103446013344573552205012584202338540307636044036346354972542,69453588567986848527576060253200028425802986842884379790606871268154374856565223334879822221888567167,70000501414317122161978666454241491177227762415341632605034304565483520386647845583013808042263295872,573444107586085859280191383896864556324742206955731465663349164326750658646823569386587938383749693159298,38182514110635355521276555665405798001968394859544379751798295777151664707818116416476501183659388555295841171331,70000501414317121797728249161917290379828654885931837609583022243207360151933018756969254566286702468,568963797815958862357076375124669065762266952271572491745930248786192600915273294465546421104018532185989,568963797548923816219388638523617525049103021809154073589572544304108969421778336713234148577965968045958,4660951429520783902469231362668449959679439414389436416165992122799677471805805801078278073935638148853905287,573444107586085860275020107930397361062255875843782396544092667203046013460010795086686177046646835230600,4660951429520783902469231362668449959679439414389436416165992122799677471805805801078278073935638148853905289,4660951429520783902469231787627270134057673678021728533810752950826173514461326074912242704320950537493264266,38483182627596004523142909074641109027868630436416468435752113279692578856533328808205800550465337394741691660171,4697654129345215395891468392893086362423979708113474183899918664936212164287762260099161629024809021499094924,69453588510942875204121514093802555676533486678791483839465333149381757537675763366911167166549178253,29856974738309073029344614770063246,64636552829361583259503460461236402775953435986186939716563053045160533998339876679949118909794861192673442772879,568963797548923816219388401379608190415018367072498328978869990711141368570642910917602560633352981952400,31073342862147170814368618616211712386946282621333856724416103633240347977355679738385919569355050279777178196263534258665373,8478221253777206631101051132269058979691091514962100872356459683179264439096534833285328510498791,4337689327643883175483112079292559592980925106206266260370192876863948948560794349685677400440418090072033360781145913320,35534340885145104696559776265632969797586053591554892617272854639288446418102633534607976010166990175652637574594068209580011,568963797081644049586628514309119812961351763198737613265295198312202666080191524725902557401762291103724,2429048211008264484406577230646254573990807406018444313499371860466481025300739952907024739500631595636147931429691085296465118083055,23079214782292790525344141894374588387412124983438614081993945983872618132445667247207378946231170804841101335755205770781771620981782514,37731281987571297157834061399113339579768240335780209424256214932486140252064263355188628364572291667966994528243,69453588510942875082615774577074668699285594542146009189981614451334867644155511401129038640343791605,4660951425692828025694161745519383265171036403178912774677833943771427678262216083627760590296464643990861823]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 10446033487931867475468062511422982815209752917183931320957888886194714800070337001036485638756348773968425225653801848650911787084405362684880991774214128975117387008051588001308805790429237275509381949476109427047827683075777738891505000498186461918554873532160691223336377260255591000570417713345954968921237923652424621919530493517936769513866358267864510036753615123185316971689725588445288277426343965250448019872969830355214778282907217936153313848307795700734566594301345251669511369360706663012504227452231736663855117036036655258824880664179747989491450963950124898714779330274255552658098796254708377483189876818337465634847466797712153405785676458918756858732825356466806411320374203795451561406240401364811066875930167868396663499335491482676884582519446477594278810477975309520255666867260800446835995620695570264632335729844754836044917958787258882038544267861818804901670343344010555815172715398468319712504036855206792783301676433906587764665468984134754020173508512149873929963059946074740965078479722378943754599605934807506618919190603185198197542705778556147383536641893378011772858702238709611184639921274328130616461981595224405851788597712915730877693461830749414460092927796013408933692995031714472037495028670232896196701055541363712378480949480447998248515313765494245321668542757425779571138851922432837807529684429490519578790183513857354454425367200146935708044849148191064536374980359770084590278634179043140496542860892432883202843519725599252827928386810704623220966795721183488726299125286820055107362144741211696196614115075403725801780481669823219497030215992013435856412279878650275335583551431200786487936132210572004539669159436882124476458916666685303326320791691912020460982730874016679255871594782367517865731756367131378891346765230107177780931477493506814911323264946327492086168745885009356313936744780371152099171262931868037197191654502431443655721355058191128595013627027396610376744507269010068538550903471938327059143453851601283955595679364953205779326134615833232635806429273744346549741665755588113601050207393215195358518816862834568866523816255284472881351459818705255304682458870451938963004310842487991466482113130452588794059702076311443305082829739923340122212527341043083460476925050175779350198027785419510077261590661300974619035253475118806639405150329510409755506577365654025898955364422172550447532483491345071615237814301666418872677568620214700186276328638635755826574582923698744695748015021363891531141372180506211007719478639554509267905562914875719876249345236609598122181965824784977547641851316630349535004742012211884264923184085875346747523416512092548600608042075563657756996945403362455693157654072284696375228214233960305331749835387086784495799130450976109676601371262236687262349242432593847594000102517317511349659369940186562109729253367306385953548300558938442173154312769824365764697959957898577261984947536431752570007482129130895862658973593611299277)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1034939117892725418833368810194036250298629565231614607570624339087414494414053759473705662482,8478221253777206727421975538556619554857432925606091663871276071557020483904256344570809899137071,2824648595312893696030530920666310475922838669942164109673645286894377022734919888547530676917677491678192193148679207068,8478221253777206482869083069344814820275512587256864813032974213784177576197292152813928027633855,2562385144524194565073520951429024765730480416365711483794355634239598912122818402079318705792335149753852489353744464065,37682752606189445923608941689963862220818664237289510391882328592649110052127120033296384508911741470042140216170892614547650,69453588567981377485908095089893140944164149969108149572774135518970245109613538171738227800279202145,4660951429520617016251379202741764414847673302462287678674929762294176158797165863702172379860247073809086839,63581699928547938285789530235022735714707533052321,69453588567981377486056319820287879773432880780170126719247854074673429197799939601601424572354247155,7542998195217990218769867663642062298264972980379600749373408286367300146083368476438554361225550301322364372342461038208198982098571967907475077631]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 828733753193412105650177521732235750659143798943468252124559794649189878570620899715565533648515394267305477904161714907145997488173678054055461102384067823422051579603409138990574662879275068196766440598315120996073744085433082140378858605595918841326126763458858317254490799915875924870360153457925796564110813621203260517195227547344572662221136089480537798863851864335805458308423364655036101094429940269578680683370267040292964361234115036209413232023300887885125128285557651556381191184438703646182809966127379781473972134110108435455854511996287849724380693800823548982358145011637492266436319687304977482360272216182770555422185649426249945893969396508893232286697323516623016595888221285886041195321829133439160525415597103322640242989855888929393920625914448218478741311803566846225993422857267695854723086561926344623975540580890024419975892833211334975216119401938728795707484505251460358488157987061214866489756709194673425612841486631902859190537853797355818972898915741609954499097018749655402436583351285027324143352766147701492812833886940742455186607244563500990473147679242118021359824225880808749040409847093522229796360937074699823612106547811099503387346267521229882496452273004860226065193903288378040602063370296960438431274175892670772478095258691447821359192672002418494419432568857057297684404485471674265311549587795159329422163845967706225320715320735352059041946094533540835014873677100129753326802495487656053377244997882625466246471680203875177513852954918358161445506289720497134094320595506352930609485872628262117288709872410297361397926304797290748426825886002423216977615659558982965958150635794683354379722564231052322951656032896868330000723692098276618559890497661746456269869121640912298864114534736644937290366610136315759521458556786857430556514086955616374119524511062894047188120051550561110453856283551867100366540850613610181942643306675007590322065599173098518280136647464214261122177072255272615147844069822185257558474589739507373529558522348973661183854050331429361561095665546298078677425681082839387863476197147489776560270415323159301473103239823368941926744527971740782880815961375264617629285519705956534712108430300996662897151345219104706137459299255311639952334409026988074999169834074117712528860583906700250096851491004319223705741326728661439125952841622954287294036425472498974417837733488089649762639232173666940752388128571323442012951438780042448107813963350836234178311061081863385011128266443162595827426878865596511497787163890498576968604631806413749421705095870306860334510688384555373612834425437745510916638945183180689056426145910928467083878853763292416113327694375303408107395844059061841829547483674800897045651879568218157691314156320373503101321808894770288464043879092284584088189872569195737829662900984174267500114062566317978063972702277180)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [69453588510942877754185731318465944135422727288539174395872895087995356035510700078032632327956445722,8478221260739914243885265513902971306660662838025897164645280214474618945227494699549506339453487,568963797081644033672163443456430536102150804340758587170604924375457456295104974350676846369330801261104,536890516939954054914922337352594939536364182409777228685960147812303482400609848752585912606120123754282867239270976,568963797081644032676788425335395685984547590489260143202193624629605354326105528143573162204161743370827,3644646609242095422067195558476,28559851264043978941098753940011598,4398207114772397192408133080786963331435617080929775162117593291991750001754684855682212706304478280052571819322925759055,19808440474224225050887497226060109915841523754309396399162503817133601819414138587480213843998699321110989622967115454739941735513832020,8478221253777206430983370920053060145161160769078967362717348208666134746374038861236600081332829,68544527687098608882677476704307758704414923337493857240449579504651314014645762671251226371054738192078735522400,69453588527240657959529656878158449721615610704039498416439351727487748491673702769342425100691028578,8478221253777206727443687880504799703209137635471961703397501612013014987551477777369299656227429,1034939117892725426975000084692831241018464448654983128503670135890266653438415135030097590886,568963797548923816219388534772094991803275495026273058987705302410257947166245425656299216940672122731111,64786859554659108586161720514578961844811143714114620146669171217964979062234719469173605931812504792342062021226,433460250674449904229666596834493013624559888199360494269291389153773700132417673595891060481049751166381659305130603,568963797081644033672163443456430536102145867827086623552478459467909784243590026143079945629740755434093,568963797548923816219388534772094991803275495026273058987705302410257947166245425656299216940672122731118,3550906373525001875504788991533715153455482333540679408282872982209080485999733026961516838183547855749899693219935009391,4599945386497735098096794639888154341739153962213668881524200317940266533019016242151591487590744058143662059595315133041,4660951429520617016244415584665943281291544986650132562355163234822998740674455931429422409687133381279726194,171958756330810543266862059478929636579539384825548266582229090526531158499902666962373214774325848303744968639210934330768603763,95758064194107092690611397157447522455872590223627295843661053132660401844078616256641656341914790470070922445946358014658673370040407392129698567928436,30506011840789042396678704749787773,568963797081644032676788425335395686051954039978884113445075454478738280302071150802365932552366424439423,23079214782292790525344142796270053576903381055181039323654651834320660313497039014768503436459824455704484994531749813686794920573123433,1034939117892725402550106261196446268858959798384877565704532745481710176365331008360921807769,463028890820550483679303804265614013595486866423768605410951467662354807513848554910747616305700443586378009619315610,312791155337426094369326288016238374722959035200892515111615579928048923080764387902461671324316946899026934308649885,2562385144524194565073520951429024765730480416365711551202451633223034699833289006585776119541852187656136211641684573086,42090544034732784271695180545245267092031816690298380101824481589277107161465285758057763916949197909800876358561,162265202058738976248742850203689860449441425002799169138789366058610604841664341650733272221943397231375832103249664736998016463518100994981,529502640778161447309596634856434492205276576564446120762907239801623820996837735868647861147003148103716000432765866,89206238223502819070575538935960423396416441989837671442108622693242814361473546936022250453023363787408350035634745897660301976687186215492593947622325,20991059103942202262461730061487489744040170568844685601518434039089741353792140506935725883127642453508849605615186314640325,4660951429247210675655988114105426932374907601450294347965032283670671929042880808872073053419604742733151193,156867321644046279399703091632855333851,19808739904950987847742832135232983756042909285953007288553984974210695098533138296069661923253561995697647508168138226410972146680577007,69453588510942875082615774577074668699285594542146008459141478467554976695575035412786100046611463152,1073205275310594138600335848020127162762929327874005229554738627923649070701262497185934772610670173693748570518597079952863414578136205605583871]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1074606230842076126714481311957682244934742122147825367789945889749327056688626033546827247014149418449816515576337638838035225550789173339838360339423111377160108021176924731130598235908249853211772199440888209528217949507155023775504810311984017260073931534908544857405838825130793540048716788445492789251011398584839264527120893839333066126146949621141492963167562663514466511486099933150930635123940394699747818947234399179913251791183872548685831939314210725332828592040172647793822947920867385861860033552380987645321673572694898097952306216429343056798220018939756943014504440103837127382235878472370414563626501836847306642475911962597246693933110952444860408587929793012331554531675947249669674888127954751430681954085459330618718883478604145837867160252045699880416197450370393297184455951651793091309877321931247845466067373842388565289043679521619829207425944500381809778515945655550541356209759845552918993776950498632003121808672767409777056556181309510321073447526388213055787409821104215694061566411133069017945269100416396817031960342610920428073096109683568796921483334589580011284119240945657288432405943652409060380065072215783866938629670617623287322840579991593032948696254474281001148674164598577993240547839736815975376680133665217639318180207444623694851649884066446198041096033808575386993000542355433391679282532900153527962200828200822958719176751588260193338670035784017971701277701911145408621821856153084006464519936330285816906931635656545756703275036181393949695438752268020433448697638839518760938188678806036091819280764463214572459203370299816547636671819899064492436386244190069264907559309113879041209017436882544246996639635756880047630083812681425405805059080003043347113110874084078463095570825745732919769684445723591152831268950982968297636660800997878193791019412156809606949180108750243984112441620164888897638732821282342061864377282889650019379255096076876831615973085695705900961509332843506325815313291263453115714258999006463735831869832284000278767055924992786118569393229008669999216500816674524737498810918450268380387663960039285528403217239093315734768959349481517580977304277438946180578869309283326407448173412866129119283794929113762353305402226913010327029659317430633584637339416849461335828088002730145870703193363705626963766275274764927800682161354397125464311342591246727020444126975204564460450900710749809679676365382679985865470332903807342780535851785133339504404131713387010562300930899751348591924791236412993817204600981981607718499246972262834051938971656905286329601408604138677877186954908076678584546345132933520786225366438030486317298002359557139797309804473506409744860718932678887249670672359442857244154387999148376363517723579973251594904926717254043656502967883858284462609862365640347354197024151290346822233227825846812523238793725884405630344999648434977080893287479101951847802659517760540660811068547188270185006936736992140589049929851198261780396115385700160094868987005765227230580992772668393257036627468515830498695969844551110374940014196728496985367281468832904331973807559154687773600964681)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [126335341539639330371966524720982613324459806867063904899880942080114171374485041175444975]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 496 s22 15360 (Replay.Compact.unpack 496 15360 72654880043280948417166644213370912934246184850152300967114365756835297579082925740331302140371130512798996975826228797345131709109961822889807420000525318816391024774883662059806572939236220735604228628264895308520286748439910410126796814153474418896450583695742073763744497967847421999605001641364331440113594827264331988528772336401445828428305137417917723586584986241758992164329006664381260436461708389714362191064087506248594567065650317512471389509881368769668215107405380690289190585168037587606607044437653764370412241344572958505651472575288230860585454470575625936049781421637086345272277575023887692886818198496286332675311852687715418893342521350700575919880127708883421750891850599684827598145864479780655984787122811458241521024866776207509211108891237911917585802922129034188200717366521681202757843357855304110291958382201551238739627724336267611255335387251226781196415658869140918281857953417395129900966119700946421491588117346432962927523021756691889940551212713391944690449453967733922273266237943452619431545120973772124348098960271150655862954552338017206362694060338221833504152460033979907066467995457531911052689348671844049494794390676768932199410509870633219067313419377787508377587961128103713267672013566470979616318792285080151790697119708076618852203673963210735692246799382809051125185563996465993294819374252579819796584574145238158086032076276205459952478113676692689965416385925823485710510555158932490612262476324500416310685052659161773792096266902010734636844503982924839063347785650538836070216700477675584405236111019204057545188283151009773315006122187317979878186529465065755087045477037079117961574762401190075452586810148211862857664150681023981533168088430578346961110134384444401586228949218847191134002647225565897629922908090666663934219221573331134754962403830514388492755691104528713188482755309916104632335053890235659827486441838495338090099327085291742154255627045118340349939939890568199461391383039206197184929814214204246261407214946337699963420488656597845706961699448537946722392156769815756647447619357869972002996368968524994678319601279358099152261376110167362596625528690071228994017677749647746103117922436452611753757413264112793583367176934463442369511793666912396097842168471085349878176760667171614064755361732353502970923813957506691392667582872994852875232021031226066365690150698204235628582462902021114975464639028304932458699372029816344366978501215365770517496262606612272330089954278817467536259055676977608359882055375984399884689265111732864353250508111100308111222744631591423326285371329036386225214036925812954061570993847298504259152539940376643736097560636203175303845480238204)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235109661292451677660875027481716886112983870377879142408 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15855
  rw [show get s23 15855 = 32566525340634699967235109661292451677660875027481716886112983870377879142408 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235109661292451677660875027481716886112983870377879142408)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235109661292451677660875027481716886112983870377879142408 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235109661292451677660875027481716886112983870377879142408 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b63,b65,b72,b76,b77,b80,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b63 b65 b72 b76 b77 b80 b86 b112 b113 b125 b127
