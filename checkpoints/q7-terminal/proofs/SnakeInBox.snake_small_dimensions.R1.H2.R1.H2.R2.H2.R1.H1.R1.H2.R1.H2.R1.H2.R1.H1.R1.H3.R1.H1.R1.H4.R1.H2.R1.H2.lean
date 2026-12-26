import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 13745036271623)) (.fork (leaf 13745036271621) (leaf 18143619719177))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 4210959) (.fork (leaf 79720028971023) (leaf 79720029102097)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 31339638366229)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 31339772583959) (.fork (leaf 18143619768341) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (.fork (leaf 4276505) (leaf 4342041)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4358439) (leaf 4374823))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 61027123585039) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 65424633258023)))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 35738356228151) (leaf 31339772813337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216672799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387291323400549822449958942) (leaf 70927023349823)) (.fork (leaf 4211007) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511814693861076803650))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662003570263212038)) (.fork (leaf 4309319) (.fork (leaf 50033081294923) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4391243) (.fork (leaf 59929625469003) (leaf 822053845287203943693542785036)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 61028197556239))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 53331750412365) (leaf 62127843434573)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214392852)) (.fork (leaf 53332555800661) (leaf 4243797))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 53332690018391) (.fork (leaf 48934106603545) (leaf 53332287348761)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 52233044189211)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 52232909840411) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 69825498701915)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (leaf 69825498701855))) (.fork (.fork (leaf 69825364353055) (leaf 70927023611999)) (.fork (leaf 53332690051161) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801751228515)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4260201) (leaf 4276585)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 59930565173323)) (.fork (leaf 61030076801067) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 62129856946281)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695761)) (.fork (leaf 70926084153393) (leaf 62129454063665))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627683438675) (leaf 64329148440629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 24] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 40, 24] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4243829)) (.fork (leaf 4358517) (.fork (leaf 69826975260759) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 4301323) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997233119347)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4358525) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4358527) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 81922811273347))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 4571525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4473223) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 128106594902153) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4456847) (.fork (leaf 114908697059469) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 4424081) (leaf 4489617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339626117) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 4440469) (leaf 1005271995260933923337441165334)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4473239) (leaf 4522391)))) (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 106113677910161)) (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4538785) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 101716168335525) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 105015105872015) (.fork (leaf 105015105871919) (leaf 131404458745999)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4522421)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322551)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873)))) (.fork (.fork (leaf 136902151184553) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 1104319288916514748262704726078))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4555199)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 114912724066501)))) (.fork (.fork (leaf 119311307448517) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 114912455614661) (leaf 114912455614601))) (.fork (.fork (leaf 114912455598217) (leaf 119311039013001)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))) (.fork (.fork (leaf 4506059) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981)))) (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 1148880900271092483464258256976) (.fork (leaf 4506065) (leaf 133605092925651)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764563) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 136905641107669) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)) (.fork (leaf 136905775325399) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003407790235)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 1183547452611514839355532492894))) (.fork (.fork (leaf 4538847) (leaf 4587999)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 127008828350631)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 130307900154029)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 1223161534459014884902752075886)) (.fork (leaf 4489711) (.fork (leaf 4530727) (leaf 138005287166179)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 141304224751861) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775308983)) (.fork (leaf 141303956299961) (.fork (leaf 141303956283609) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768237) (leaf 141304224768189)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 117110135758901))) (.fork (.fork (leaf 138000991215671) (leaf 138003138699351)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 14228217940) (.fork (leaf 16643981323) (leaf 16644137080)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 10200834072) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 12080021539) (leaf 12214255651)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 116560312827956) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 16644595832) (leaf 16912449603))))) (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 138552156323916)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 136353804124246))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3137675) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 62 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4137099) (.fork (leaf 21543125008) (leaf 23690608656))))) (.fork (.fork (.fork (leaf 24764350480) (leaf 25703874576)) (.fork (leaf 30133059600) (leaf 30938365968))) (.fork (.fork (leaf 33891155984) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2482323) (leaf 2531475)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3022995))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 4137107)))) (.fork (.fork (leaf 18321965080) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22348496920)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22482714648) (leaf 23690674200)) (.fork (leaf 24764416024) (leaf 26911899672))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 30133125144) (.fork (leaf 30669996056) (leaf 30938431512))))) (.fork (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2727971)) (.fork (leaf 2744355) (.fork (leaf 2891811) (leaf 3022883)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩,⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 38 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (leaf 3530915))) (.fork (.fork (leaf 3579939) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 4136995)) (.fork (leaf 4137123) (.fork (leaf 4169763) (leaf 18322145326)))) (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 26912079918) (leaf 28522692654)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 25 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 0 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33891401774) (leaf 34159837230))) (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 23690903604) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 30133354548) (leaf 30670225460))) (.fork (.fork (leaf 30938660916) (leaf 33891450932)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 20335476790)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 30938677302))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19261816896) (leaf 20335558720)))) (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22348824640) (leaf 22483042368)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 14 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 25704267840))) (.fork (.fork (leaf 26912227392) (leaf 27717533760)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 32549371968)))) (.fork (.fork (leaf 32683589696) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2236611)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 13 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 49 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 50 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 4137155)) (.fork (leaf 18322358344) (.fork (leaf 18859229256) (leaf 20335624264)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (leaf 26912292936))) (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 30133518408) (leaf 30938824776))))) (.fork (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 18859262028) (leaf 20335657036))) (.fork (.fork (leaf 20738310220) (leaf 20872527948)) (.fork (leaf 21543616588) (.fork (leaf 23691100236) (leaf 24764842060)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704366156) (leaf 28522938444)) (.fork (leaf 30133551180) (leaf 33891647564))) (.fork (.fork (leaf 34160083020) (leaf 18322456660)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 23691165780))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30670487636) (leaf 30938923092)))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 23691182166) (.fork (leaf 28523020374) (leaf 30133633110)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 47 0 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19262275704) (leaf 20336017528))) (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22349283448) (.fork (leaf 22483501176) (leaf 23020372088))))) (.fork (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 25704726648) (.fork (leaf 26912686200) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32549830776)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 14 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 37 0 (by decide)),⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 62 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 21544009852)) (.fork (leaf 22483533948) (leaf 23691493500))) (.fork (.fork (leaf 24765235324) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892))))) (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 33892040828) (leaf 46440415236)))) (.fork (.fork (leaf 7291573) (leaf 7586683)) (.fork (leaf 46708883464) (.fork (leaf 64700539577) (leaf 46843117578)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(missingC h 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 1 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 2 1 (by decide) (by decide))⟩,⟨(missingC h 3 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide)),(missingC h 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67250987707) (leaf 46977351692)) (.fork (leaf 69801435837) (leaf 8815633))) (.fork (.fork (leaf 9110581) (leaf 47380054034)) (.fork (leaf 77184312003) (.fork (leaf 9716863) (leaf 10011811))))) (.fork (.fork (.fork (leaf 10306759) (leaf 10601707)) (.fork (leaf 10896655) (.fork (leaf 11191603) (leaf 11486551)))) (.fork (.fork (leaf 48453926946) (leaf 96648258259)) (.fork (leaf 12092833) (.fork (leaf 48722395174) (leaf 101614920407)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide)),(missingC h 5 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide)),(missingC h 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 16 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide) (by decide)),⟨(missingC h 18 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12699115) (leaf 48990863402)) (.fork (leaf 106581582555) (leaf 13305397))) (.fork (.fork (leaf 13600345) (leaf 13895293)) (.fork (leaf 14190241) (.fork (leaf 14485189) (leaf 14780137))))) (.fork (.fork (.fork (leaf 15075085) (leaf 50064736314)) (.fork (leaf 126045528811) (.fork (leaf 50198970428) (leaf 128595976941)))) (.fork (.fork (leaf 15992701) (leaf 50467438656)) (.fork (leaf 133562639089) (.fork (leaf 50601672770) (leaf 136113087219)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide)),(missingC h 20 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 8 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide)),(missingC h 28 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide)),⟨(missingC h 29 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide)),(missingC h 31 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16910317) (leaf 50870140998)) (.fork (leaf 141079749367) (leaf 17516599))) (.fork (.fork (leaf 17811547) (leaf 18106495)) (.fork (leaf 18401443) (.fork (leaf 18696391) (leaf 18991339))))) (.fork (.fork (.fork (leaf 19286287) (leaf 19581235)) (.fork (leaf 19876183) (.fork (leaf 52212482138) (leaf 165376123659)))) (.fork (.fork (leaf 20482465) (leaf 52480950366)) (.fork (leaf 170342785807) (.fork (leaf 21088747) (leaf 21383695)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide)),(missingC h 34 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(missingC h 46 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21678643) (leaf 21973591)) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (.fork (leaf 184974304027) (leaf 53420589164)) (.fork (leaf 187524752157) (.fork (leaf 23186155) (leaf 23481103))))) (.fork (.fork (.fork (leaf 53823291506) (leaf 194907628323)) (.fork (leaf 24087385) (.fork (leaf 24382333) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(missingC h 53 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 56 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 13745036271623)) (.fork (leaf 13745036271621) (leaf 18143619719177))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 4210959) (.fork (leaf 79720028971023) (leaf 79720029102097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 31339638366229)))))) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 31339772583959) (.fork (leaf 18143619768341) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 53332286906393) (.fork (leaf 4276505) (leaf 4342041)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4358439) (leaf 4374823))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 61027123585039) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 65424633258023)))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 35738356228151) (leaf 31339772813337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216672799)))))) (.fork (.fork (.fork (.fork (leaf 787387291323400549822449958942) (leaf 70927023349823)) (.fork (leaf 4211007) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511814693861076803650))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662003570263212038)) (.fork (leaf 4309319) (.fork (leaf 50033081294923) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4391243) (.fork (leaf 59929625469003) (leaf 822053845287203943693542785036)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 61028197556239))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 53331750412365) (leaf 62127843434573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4391251) (leaf 841863304062557166928214392852)) (.fork (leaf 53332555800661) (leaf 4243797))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 53332690018391) (.fork (leaf 48934106603545) (leaf 53332287348761)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 52233044189211)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 52232909840411) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 69825498701915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (leaf 69825498701855))) (.fork (.fork (leaf 69825364353055) (leaf 70927023611999)) (.fork (leaf 53332690051161) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801751228515)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 4260201) (leaf 4276585)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 59930565173323)) (.fork (leaf 61030076801067) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695761)) (.fork (leaf 70926084153393) (leaf 62129454063665))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627683438675) (leaf 64329148440629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4243829)) (.fork (leaf 4358517) (.fork (leaf 69826975260759) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 4301323) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997233119347)))))) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4358525) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4358527) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 81922811273347))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4538757) (leaf 4571525)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4473223) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 128106594902153) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4456847) (.fork (leaf 114908697059469) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 4424081) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339626117) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 4440469) (leaf 1005271995260933923337441165334)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4473239) (leaf 4522391)))) (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 106113677910161)) (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928))) (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4538785) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 101716168335525) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 105015105872015) (.fork (leaf 105015105871919) (leaf 131404458745999)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4522421)))))) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322551)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873)))) (.fork (.fork (leaf 136902151184553) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 1104319288916514748262704726078))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4555199)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 114912724066501)))) (.fork (.fork (leaf 119311307448517) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 114912455614661) (leaf 114912455614601))) (.fork (.fork (leaf 114912455598217) (leaf 119311039013001)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))) (.fork (.fork (leaf 4506059) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981)))) (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 1148880900271092483464258256976) (.fork (leaf 4506065) (leaf 133605092925651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764563) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 136905641107669) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)) (.fork (leaf 136905775325399) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 1183547452611514839355532492894))) (.fork (.fork (leaf 4538847) (leaf 4587999)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 127008828350631)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 130307900154029)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 1223161534459014884902752075886)) (.fork (leaf 4489711) (.fork (leaf 4530727) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 141304224751861) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775308983)) (.fork (leaf 141303956299961) (.fork (leaf 141303956283609) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768237) (leaf 141304224768189)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 117110135758901))) (.fork (.fork (leaf 138000991215671) (leaf 138003138699351)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 14228217940) (.fork (leaf 16643981323) (leaf 16644137080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 10200834072) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 12080021539) (leaf 12214255651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 116560312827956) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 16644595832) (leaf 16912449603))))) (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 138552156323916)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 136353804124246))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3137675) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4137099) (.fork (leaf 21543125008) (leaf 23690608656))))) (.fork (.fork (.fork (leaf 24764350480) (leaf 25703874576)) (.fork (leaf 30133059600) (leaf 30938365968))) (.fork (.fork (leaf 33891155984) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2482323) (leaf 2531475)))))) (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3022995))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3678355) (leaf 3743891)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 4137107)))) (.fork (.fork (leaf 18321965080) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22348496920))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22482714648) (leaf 23690674200)) (.fork (leaf 24764416024) (leaf 26911899672))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 30133125144) (.fork (leaf 30669996056) (leaf 30938431512))))) (.fork (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2727971)) (.fork (leaf 2744355) (.fork (leaf 2891811) (leaf 3022883)))))) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (leaf 3530915))) (.fork (.fork (leaf 3579939) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 4136995)) (.fork (leaf 4137123) (.fork (leaf 4169763) (leaf 18322145326)))) (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 26912079918) (leaf 28522692654)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33891401774) (leaf 34159837230))) (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 23690903604) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 30133354548) (leaf 30670225460))) (.fork (.fork (leaf 30938660916) (leaf 33891450932)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 20335476790)))))) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 30938677302))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19261816896) (leaf 20335558720)))) (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22348824640) (leaf 22483042368))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 25704267840))) (.fork (.fork (leaf 26912227392) (leaf 27717533760)) (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 32549371968)))) (.fork (.fork (leaf 32683589696) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2236611)))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 4137155)) (.fork (leaf 18322358344) (.fork (leaf 18859229256) (leaf 20335624264))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (leaf 26912292936))) (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 30133518408) (leaf 30938824776))))) (.fork (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 18859262028) (leaf 20335657036))) (.fork (.fork (leaf 20738310220) (leaf 20872527948)) (.fork (leaf 21543616588) (.fork (leaf 23691100236) (leaf 24764842060)))))) (.fork (.fork (.fork (.fork (leaf 25704366156) (leaf 28522938444)) (.fork (leaf 30133551180) (leaf 33891647564))) (.fork (.fork (leaf 34160083020) (leaf 18322456660)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 23691165780))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30670487636) (leaf 30938923092)))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 23691182166) (.fork (leaf 28523020374) (leaf 30133633110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19262275704) (leaf 20336017528))) (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22349283448) (.fork (leaf 22483501176) (leaf 23020372088))))) (.fork (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 25704726648) (.fork (leaf 26912686200) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32549830776)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 21544009852)) (.fork (leaf 22483533948) (leaf 23691493500))) (.fork (.fork (leaf 24765235324) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892))))) (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (.fork (leaf 33892040828) (leaf 46440415236)))) (.fork (.fork (leaf 7291573) (leaf 7586683)) (.fork (leaf 46708883464) (.fork (leaf 64700539577) (leaf 46843117578)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67250987707) (leaf 46977351692)) (.fork (leaf 69801435837) (leaf 8815633))) (.fork (.fork (leaf 9110581) (leaf 47380054034)) (.fork (leaf 77184312003) (.fork (leaf 9716863) (leaf 10011811))))) (.fork (.fork (.fork (leaf 10306759) (leaf 10601707)) (.fork (leaf 10896655) (.fork (leaf 11191603) (leaf 11486551)))) (.fork (.fork (leaf 48453926946) (leaf 96648258259)) (.fork (leaf 12092833) (.fork (leaf 48722395174) (leaf 101614920407)))))) (.fork (.fork (.fork (.fork (leaf 12699115) (leaf 48990863402)) (.fork (leaf 106581582555) (leaf 13305397))) (.fork (.fork (leaf 13600345) (leaf 13895293)) (.fork (leaf 14190241) (.fork (leaf 14485189) (leaf 14780137))))) (.fork (.fork (.fork (leaf 15075085) (leaf 50064736314)) (.fork (leaf 126045528811) (.fork (leaf 50198970428) (leaf 128595976941)))) (.fork (.fork (leaf 15992701) (leaf 50467438656)) (.fork (leaf 133562639089) (.fork (leaf 50601672770) (leaf 136113087219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16910317) (leaf 50870140998)) (.fork (leaf 141079749367) (leaf 17516599))) (.fork (.fork (leaf 17811547) (leaf 18106495)) (.fork (leaf 18401443) (.fork (leaf 18696391) (leaf 18991339))))) (.fork (.fork (.fork (leaf 19286287) (leaf 19581235)) (.fork (leaf 19876183) (.fork (leaf 52212482138) (leaf 165376123659)))) (.fork (.fork (leaf 20482465) (leaf 52480950366)) (.fork (leaf 170342785807) (.fork (leaf 21088747) (leaf 21383695)))))) (.fork (.fork (.fork (.fork (leaf 21678643) (leaf 21973591)) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (.fork (leaf 184974304027) (leaf 53420589164)) (.fork (leaf 187524752157) (.fork (leaf 23186155) (leaf 23481103))))) (.fork (.fork (.fork (leaf 53823291506) (leaf 194907628323)) (.fork (leaf 24087385) (.fork (leaf 24382333) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159004980933183323050757386932231,43893531317140859200334999466348553,29856974738307892275596510602104843,29856945013238511299420266272559117,2416681423240792168138723168280,244597423605448176702958263867608043546,1644360053834124907879560590187592116539422,186104251986539797038821883895200616490,186104982787173698806800374975771217966,769630769202,204715715923834479875035254791665913920,252573765106094788093570493781053444162,180786690887054981592196098807461843011,22717804197570936019325552790081610,43567507215594198805125342282715215,3763488851832612090560235606263,180786690887057399296261375476134842650,4536095224758256227553485590811,32886730854116157514563312765433374896712696566047,29856974738307891843248747082846499,25151990491887668129870123727786277,334986226631124635566015799560618381608,244597423605431251298329449129104019831,27720433160354758784526786173949073381755484320173429866511299611691585994,22717804196366732980586534314742222,22068687851214777970012097658524114,233962301564917945434038904101108486612,204715716399240931661029344854877540822,43567269502090665129625028923593176,206045106198743160584691743550461383130,244597423595527730689204753130610758108,233962301535226727747133575536386150878,22717804196366732980586532435136992,180786691055417244786286724495748370914,3169205089899514502266808701411,34400878286054996355003299541553638,139864740327,334986226631124635566015735788138664424,145237709289,110339658219,3644650234838908657026756776428,299841939787446574048645613,281815159004971260743622292214492959215,337644439194149424428049649083057312242,3644650234838908665822849798643,24989711405599679413259709092336117,147387617782,200728924778480370160554273330523476471,111951057401,42269670743487100654289191162679803,29856974738307892383682901658997244,2308629782568823610469485178274284269998589,149531234814,129667011071]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 910182767347200133115145728789378023204383920220829239597116245401368433267898345602178197076774421578202656400552699766878130503963799833224386513612632148626631115239627407429600813745625954032152367921105970962510807977485064688100750046178782744240234134434908051422041819892875055875468181659291944809892831171812000831873887661913843921923120286694233726620338120693210049024029184569452762616540397996261038495157970617891392938034377005664628425864611041102552646314137440579368881376251363439805947219892415977903434276302418807898717375028966298361936083891355520207645000258758754569298935761171839064697406474756587852423842551864812072632287624197483522258386564757037573022918066290650629301108167348055321403696863004310850973557918772078795614996250794082236177467560683417511129600210883305210061839852366103511738840771361444271443588039667746313367406812530087747044051155960010947503818079027521457490359365096753041317559193025831757180807760553459723606744762659656038499441599800581208426011376577243757701249761372707680880081058780660815595736662376018665011479623792283514769087786968942468065012720560849473054164185696944866945655481897517413973045171805483709322018508646220586754477274298486606215177241167385756377155383624168510804288452465996489591019308645139738817456122462688004764751367420213501388695476113392199827499619592936315193148164077158580084903931370808848979469505413661034976732049021082990199355147113391215459546928406009760245247270970919421598349152876862636758211343999036509035645304736928520315366113566022598833317265290912963492758024438471158993354388090789760399121735779651679528526421878205629833737058555895083877942113253457517855402386566701462877292907830841827362291661317334759554610939622210288223285599885396038416514778656312804824171691442873240347401619951178794574097998040159700797043084151893201619618159687641814844819613851469808134859883390811183752382780579110649740515174035258585441264209355669165058150856574825139318836881994448987341961829410197141434740351075429442607564789118332451252539169399008090279430598769545024474355164469762944803704404135271954087222388002870511901854362567745213812235353988245980170240209253947579378088547884603134743529853051235583904076829746771130060732681052603685128981874907900971538167925940379507938516776075707628096314717823232260540281226720100491095857054051129290792334018868286301246404264774457929466440184790386670141685327064779389483431017004664430100951907479824129585958447703485142282920101067032821830810955359686887489964729710183037758762472283552450065359706573301309447903270685401337427964056723364683172109930625905410997696806231541067047602246108916122758312964625479357100024306529320624976509115761290922272528519637307488263147547855204209942586166208767393156388263413623391092449929740282307945270493815337349056604342936876986274079505918519640377246572664726802270950764327409274322879410269924336801977420736035559156606331929571497876409715064121507777289028954065266691705350667322026512934624421982873980926)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [146314007040,139865002497,149533528578,136650199556,146311647753,281811264772426257750606996552715342347,223676219365146526047015440,15578396065443909484708332898619923,3288099320137791868688260272660,3288099321908733349556975440405,310722420152270789985178135,2991094064391856910206391095833,232140323415797669238149661,1045470398483147446394245491138854889722400,3169281252668872079474821173814,265862232723678548598829126245079847491,34401264525765547754731697400451688,26936109646286007343011323707789930,186104252075671479867369263687937561195,43162096766047774152942870219264620,24989711368122979023220606944547438,186104251986539797038821883895201075823,2308641084901010426155525582032168899842672,34887626399937359663897861271523954,43242750948432238402841872903017079,211377615047230478881044279776985780384684517034116253166213793515922997341622434511721090,204715715329584574506237204186199102084,29856945013239396743135804331037317,212690516010896621932307325074059301515,562242102431693292999052002028019894805470660061806144325479749791306119958338656567777003156986941149841,148459852434,68632468332936899995220211147127495475525238694541064459912168723419424834682072558683300033522307732,180786691213871151963536491380830638741,25962603507745050016945417319125655,42594189297145527381072347183256222,244591987919657472650655796081387279007,24528055051130906988946654719376841281540114603043492363311797739990003597271308178080,1306785320689796263687372213384875025666723,10348640242513888695765120031128780664122118821,29856974723800339286011030179058342,757359293377278644350425545781647380288409397036323502,277024282149545463040675491710644576538291838002551075098560785847528919790503293571306159,316819917127804287419342945776686053403803684599036046862516453680692230800419328291874811471476670257996100345019568371226907316,44542568424457712653901311507501750,15416493383062681441518940687438520,372204367044940739490769006057225261755,38133366589275718217158620500136637,24649471856891702217632662019669853595869780965403843217968453419834187652441409065662,38032207387575934365326656114436303753223099430071052958425040264676981775218284649113543130456889442812141245121,30830530399281991810323858977592004,30830976061325863755319076650914507,2693952182760441666778899550926,3268289863133308068728265839311,149534249680,34400779250852148744550678072136402,200727545010068633427437175704557556437,273045696258267169903432433725470009817488188796172293359037074032383643814403026567041751,2911758290802529200292499755736,156866754083247740392089544685880349403,24502874146735860711267074377716444,562238821221711454648140361731315770082325057318098003955484218267637217712971287040112419280922325750496,1481023850745307100354381416260042962178788,207399029052197045591271145301637748695579909142729312216168671079440062439258498167739110,1644360053834124834132871930343372253205227,271056403312649735787160073064430816228438296444789820048548060121764478056862770235970285,34401264537855543892709526683783921,298534343417,347394380539,366725272316,464984642301,484314354430,583647597314,612642165507,631971877636,651301589765,720029455112,42837340469862738669863241236419344,43486615319706200879726026239841042,272548373021879095713626219808871278748739664897181863200869452052443956547900370362569494,274537665967518242282247748801458562109141489500371254070631307960016594535950503864701719,44461359499843887198057040104985369,45434994447018386152554990564086555,6225499801588508,50986810552303883037,142263740544918568964894,37870727538269164319,49653582334344368928,138791064353,138790015778,138791588643,138791981860,138792112933,138793685798,41944676733798531495709248820712231,41944914447302065171209562179834664,139867362089,139865527083,139865789228,139866051373,139867099950,42269195287456958222492404841288495,145238496048,145237447473,145238627122,269067110366988876766189375740295443096684539589793511619513362217238367838302759562777395,269067110367010589218538544071843532868036471841600429178786204214191840068812636733838132,146310599478,146312434488,1257425263785782639191200570,45041333361668068155,47023079926505870140,140937827133,140940448574,142011306815,142013076288,142014452545,42918232394773811676058716882441026,143087670083,143085310788,143085048645,143086752582,143087014727,43242988661935772078342186262139720,144159052617,144158790474,144159511371,144160363340,147386438477,147384996686,147386045263,147384406866,148457952083,148458738516,148459787093,148459918166,148460049239,275034989203906316472053962718057293177890013399361684228798929939956281802453160069174104,44867086978116139380684467528078169,149532218202,150607008604,150605435741,150606222174,279013575095184609609297020703231859898693662605740465968322641755101557778553427073438560,279013575095206322061646189034779949670045594857547383527595483752055030009063304244499297,1073008986522293454083876329525461164085173871644265693227590754366760176653154,27277047345265709923,42269848960903835281478738002482021,42270086674409139736314939791774566,164837091148735161986950438671025116007,127618707009229721599696304928916444008,42269611266746657269405941041075049,44217594224227918884573400583508842,44542112777886345611356556604085099,45191149885203199064922868645237612,45515668438861625791706024665813869,44542132587345121000604190248211310,44461220852975272587126889360790383,146230658288971620890431637675098116976,43812342201985809133755960339600241,44217990394058842542234905365320562,164844069446614031029320726785882723187,162184964378319169525456040610255344500,163514354633383332758510378084831597429,25943819126769259382,29258793910103511927,33835088852551537528,35168237905673851769,2451989777603091145361986426,37192095212952838640507,25963197756440607443559670334100348,24649471856895235911762218788329020190871266802435498185762204657750430864843994305405,37159692081219635016118158491751294,3644646608061341711345616720767,29857420399139886651724736125899648,26936753373896771997313700248064897,3169281252668908119266956415874,3169281252668872081673844429699,4437086614293784211702045217668,4437010451524426632295009489797,4417277155666058993050818909062,30830500677841897104213320446415751,3763492480381300689683561190280,3644650234838872628229737812873,29856974740725743914825768683082634,3307908780684068547398021354379,3307908778618033211142551573388,3307908780684086572792720855949,216680227991626147811965585191812043662,3347527697054273456135469601679,3684254645279851767947855532944,5031297842006212819711761978257,3565412399737351657696087249810,215350837716757361802056456785755214739,215350837716757361801984392577199215508,3288099321908733349558586053525,4555904681762703998716461061014,4555904683533645479585176228759,3684259481425906158219733635992,4120135278462438794664872776601,280485769175771770241790212776003834778,4120135273887592216790255014811,4892646137836059539611008308124,4734189810446059357422129976221,4595523601084369933857033032606,4437086614293820249297305211807,4437086614293820249295157203872,3149396840492666722633322009505,3169281252668908119269104423842,3644650234838908665829293298595,3644650234838908665829292250020,3307908780684086572791647114149,3307908780684086572792722690982,2674006099871630507778622296999,4555904683533591429792578016168,4555904683533645479586786841513,4496476307207549781085215986602,41216362206317068411627154429088683,29856826167367962444069992995918764,28559851265248772635984480359682989,25962603507745050016945417319617454,3644649025913053013600563106735,26936159182022499016046890506032048,29856974723800339592255804840252337,36348613544294680262278551577203634,29856974723799454148540266781774771,29856974740725743464459209144701876,34401264525766285732600836907078581,26936278003712760627722096963097526,29858083935000943687647064321692599,28559851261624356414445016544875448,244597423605431251003163463579737822137,68632468284048035834691710492036397357255840390707098620622384348371155905978239102855588817096086458,35374939035030261663501614721930172,26936753373896771997313703469290430,2896650335649181557428597256690425469670335,281815240302981611722361493741374804928,303082807254490927556011996220332708801,2341300877963929563555027906908830953804738,265862476172014914599450145013847561155,281815158995077412869040008558193939396,4708344172959608991269256343651826341682349309399778202572,37321971167508361692587715123876813,30994037599463303600923770914542543,2308629782974481707271758689476028361085904,29856974740727514964384231824331731,269067110366995211465110245404634449131455015773753955898589495368709205857673559577727957,27098557114181036642074973939635158,1211817838184625030151090197020772534936292505386926634733806791641587470985652274522502362515508500370394,29856974740725743986936152702030812,2232716271795233558420393656692403816217583095916719067556115910576014008697169555940680405982,354247131342993247830427383323773178848,1481023850745307100354381416260042961982433,29856974723800339718400574065513443,2308629782568823610469485178274284269999076,3308021213146746178520289317864,244591987919657472651178308204752180201,212690516020836410021178806148493480938,36348613544294680244246560344675307,272548494638779017777958537163831597203606317063740459492347626852341619969342454633862124,2341268975356205881830385713793776831861741,233962301564954213651421258353375974383,2236790343747776549702478261369315457861723935970363202611497040694408097505367523421232305136,25962752094399687139712835882324977,135593588542904589736406425160148325363,135593588542904589736406425160148325365,27685640578764331281437329255025618229914856664971827601208312312869252065228124591103]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2791477515135535333266125746902758549854937390058573635872729161209863304979334044942836072437516742368106864438763554062940224403784610170650864476800301813685980953977657783844856841773153035477639756126483178572907674631975735528864955071233836603085550778349991312205299587188204834252909518024046166561262811136289006909337686739329039119582169631644415538508803170853536012546931851271250774405079836196684867848687771254874500128015228985526128477962890968335468888091872333613668326351531000716666554090243599573709751630114430563271237963748515234362854043257242875212540346424371796509439585107549774925728995654346353662862814717563727417065746005538684034720526268377032584840463887789597085079846438327988211073904054714067176179892060047307245001812718646506183300581125496014904888788812304609967494924304155018824055329378370902724947300899634943331299931091429374778283737195517180517683596723858303888905737282300663010876570030837584045718693013540980001129542455231697317114606375285506095228151245111747711768746028541373445225153783727611958426343986935564721420915349137931821122809045816250377956732975224596929310254619178023443878557993375840208591451382890911609634551648877125309439552535771512819432333888799857604977058369706988185057457395970927002056476512024901771394106113323219738153317961449791758571310003414578497492096130824025529479333188799957254674648363570893713790089437515648704593922663937022869358774472179489554691496075406675166637707709893730942389708071478294986552307182384165322040713672860276699585559308407388053544420658310128431793404360068104567342187979490184639038287702696310203115213297016739827335570886782048400889683633674458587545362000782157553255046577892485277865984150530468128280873748815932187035267643824285590497802277953611613026839334519360627981451713145173838157885852174988548214357895174364434141552131997246934842902232724314602556604853946821008636681105860055245357032328592364548365640657604962393305328634240217559911712255168028842708163643803924793792902023669360319747856036001985927869777061696277779949123038537111043224414747971868964447153026754106442976754296994566939873219515496729298673214202800329567168846381686817605227686833362340982244091976452943304701885367469913594538526295673102187186000296485138566396421929154751491154930416944624036550497508074870343580263385409244393008163919441410684578978002149678525097897204557159939963510617141648607206958406267711089960920110395548977269261540374967831786917133779874711937531456312420952627826414971501834563067923488713727251812394041796532376626846927513201163473767477431619785884320623340698791179884902000175122518706449051883418325610456815723375556651237966485848254498612585260684019881344246905277048409283112193425408568549685084561154913067202254682766172273099724320410225716763778481100176503191904171533186270896909423235540531682163116374186270054661177062638865529140179630941844090133008996315686307810997480946832953312563863726717478055664504552492393390237522266497029463840412077715475695141954605701323564465116021390059251285342290495018559819612886298983491438769351510768995627384449593775220886729477121032417008352350912764860714779286591403370981878088311421310632841337088662286331371976420815841920666174054507652159820494243061294096430599849702221156707845815595260222650694463684648748352032004234637284832897440111333075080249270504910991771954032514704389029836606670337535808736205185530345549606803359724613958514929487828554862008671824312380921437635661055460637105483626654872327712579023569097604332207694273398151665209629977193885142238168676597634212158622294920182062782164327827156926550678481507130167959975257737828185974734835676656472281556690120757982201758618296287503586735487908655342194580309443215981898465756512267062713253133363770134633800663927562295978487092332359395900703390737317663366430871466712568806085600260429267612723476158754680980901705536466154428782217832198319751862678440537755240287224417801039206245185620617909694118405412328996394750310265764582763754104534664157183895675956971365018379450847963142736607641356164244708689406944371858428145747623590149967973222)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [68632568481776127605810129206378400691370984889651078108701925022912810306700050968448951266458211369,233962301564954213651349218352329397294,168163001309466411317407255848999982152,372204367015233805325378681560091399242,28559851377683448706725066174370893,334986226631124637632339372797094270030,279013575095184609609297020703231859919647211803161073091915102617112090157844147001889923,2068999877609126981555367684919829447742596,10074067313663562513486503837834451178288596968948971703690216020577934702913961849220232990248032058006049962,28559851265248772599960081387230380,334986226631124635565961729976810869933,26286993318060046824709804441834671,204715715834672574343773432228915319984,48213634402455081159973900874763140132195886484630219556394169,36997412994932088985341109347816635,334986226631124635566015755579347965116,3288099320875715681430851163325,43486476661956663344217073532376254,32453885830526723783090145503745216,41216391921715633288841700593538242,281816538684205374434173162794622653636,34238985495089327422093531833013445,37159860451945310204367207345001671,275034989203906316472053962718057293198843562596782291352391390801966814181743879997625568,281815159004971260741442338887001478385,30994037667172446676390344030885140,303084186616800300898129499820508058904,1022703473760722657274415963496755909464959741119472777209652403142850933811334207722539455770,40891843652660117640549271938536732,265862476172013705378482625205320029469,212690516020761455292179093841878455582,37322139518890485843187749662102816,281815159173344405303593612030386640177,383601937152499370765384421409387841644827254040018607056572228646055319213438,29856974740725743986881163159967127,5031294214637899650934769096089,7405832655303098032860191660972618321080153553078332102042,303082807254493345407579024947864147358,3383868272819670076488469508710732927718988321701657256852665978852768,40891873363221060705815666282468796,227087555714601403288047277953475121512424184862734085066952739934962050667996,1860301256413906837847660682020554365532453556990037529534722441447868644534785513,2108091701706722975203051486508943522580884575014293528246658048301311302772650176559287871295964508620818076888659530265511978518304833927290156389471723616882315044300278942042002943]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 332803555722415030601210197937373092731912297722989662004122482664006707694933158141767834203445869146857000093235431693427365476605616151704454509077969422079592693677304051718669244252283174751316778849240988374390125736300449329168459082398154922609738991064255599078641295971997610044835456835033948205575741355037594610269039657533854535615795410811390234049680169751151917224385249975812765770485838784507608583201190052724977459351258293293248373527420553207294004397588194477284064675240071622680836515780503470753473461704633991946369126433118782380920497938376264389820816890882891390081175262770557393245282093626745804059865839806772487707589782660265239213719821309924414543823270942441021518748487328236107292594553677647616623124701517096513100448838169784356950746335835300264654604241278396354582806219162309700377232524965486679533978959046443620078116759315402396076237526285317407632153843091922807256310439648818637225398371991098754922466099095274829201630300205046121480180054420688876523793278239231416192448581144628413189778052629340089817287580694529461315418858507134580270934099961988025601311981605686534282540098577532463923290805812061811026953930963861224730971990743479315127601412706215222869013432737007603075264380881217750050835946847421758591731234021262689442417665493506377619540691182945202062980180541147483775873071885690987344913599107525421592303488884659412525655678765724702793982730452025629663820722209475941874989318333693377906474065784580846978204888767146575356309662589310833318650061334362494907445624807272204696891005028558770445191544882615726032847213077431663018657477929529075123638286104527793617801241419540343450255863614881036549888581495025792692662656210096369470473758952178682867317719160093457646866932118010692384519875167454026088405676767612495207617663835054301093546495526602961330524210764688041824849436484208630119513838644031500297247670977514780548926426810269612333807445534200663016222907437088243183630081528164642979101244660883577945291550549076091242122767854612115295652727877148392828152174749619715642498527843711719820290282496431694015375479644140185588195713775709665592520132444889886167146614233345640013938861327407894192782927843218630124633661131897342961045196715686511429358848518435366611725589329271707450152536472330008744007229900108698801190771905929194214691311516629396980375889703383354052386023564513038932264823861071711307827566523122212351429130399527601397832909931757283105635461121549199812906646797691272736719198375572811301179793287880478585343056899223840309820353224348315957965304137704704278058762230726500227825704182515787001947642441432560365532569601298697789355144961014885680824684449433470239368759848995833446907633119516665946577013533536174826583131533307353147142775382767468042447068221889573440085825975380865430743571615420173079743495366463264201826664833916927621661921298245332196404355677222869827077550056578271618298951823775109383469175540862413227191977106070985357118371963551195090901)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37321971167507623768772758745552416,24528055051130906988946655723713118943409036816769800076538424316366874711516830242356,36348613616830967308897256181634619,233962301564917944548577176378059789884,45191318289781158529746954191279678,4605887303120431452172669410494802312944586488896458135387696553654154631643756906947178424828597417907852864,19179936804909312769443233098106911814829119042,4555925234239507208155616024132,26449272401930183902095359579625030,134470283546630348015702813886870229444198434117194,36348613544294532688325962169226828,19983776343620637429534239497645663155725276752,337644682622688423272516633379289798225,36348613611995263976402144514283093,200727545010089187232423986059018802777,253903155380974455616898176337311635034,1860286776770724925119631765204068025701260157207025267222281464796753209185113692,334985658634503496390561780943600490077,204715715527663444600999124053932512862,26449272401930183902095358774318687,99064256098,446096283949101959950210661,19797969284462789248712895581132390,52093929536524157818474,269076216827537053844206692393216739886183541870705212178402134255288471989065401635182187,2337505251030925999026462627438,2505891692298831159309896881776,28559851264039846780347651235780210,2814900155290158355559207658944893569799795,29938074632308680851132003371259511,343615741612568149783125404800753407609,180791640716103037802978328794078910079,269408099157023010857464874322448136472502234062624386,337644682622696886934710375181049501315,25962128096455789640779783964759685,285803329829580036330057194135986017927,36347989618887069809970807240136329,334986226591504509679803576414528870026,334986226631124635565997741180838483597,1229735796122047467318633716334462433140567283878620951770574833208370008108822049703300830982079989946001,36348583901434321181318742463747731,1229735796122047463835974768199668695283168184007251826403138500843700402476651031807023515595029221742229,200727545634048443732645679314963469975,353584951521513355536728045205090014873,25962752096817538850997489246410395,281815159094115033863545688613008447133,29856945013238510993142506262533790,10794834846150292915268020629002363708123715231,34400957516636542958292661924271776,354244615769565360657607717522465986215,5376669746770950737970920328184791239119127749778503845211046709240083706750660417886701512376181310105568140180028757673,76562153354240084250884512772166755302790841949307113009741869183657230016722511821907211249806055082,29856974738307892383735682780534444,30830530399283615249872344632399535,1227448751181777804365561656904690976883658401005677665873291659547695121697139702992752410804363662857907,37322139546697403061859105378801333,16415090826825700055800632573809323406120720054,168093117060717443690197038956795666505882535040696,281816538377193826839723596556755277499,27098388727737259745465289083918013,3644650234838872628229469378239,353584951580955029456525739244800513729,22068856289649154070303106226591429,1644360053834154618443012178489415758812871,269408099157033899893044085076450046244453651451057865,76562153354240084250884512772166755302790841949307113009741869183657148887084097215189486663781947084,200728924837970407902619165202551576269,32453885800303577860326058170488529,34401264526974473574346300805322450,350936555684355638941192705867319154388,697754600885477211883748728502318361967122274891102690549785204438,281815159173344405303521543444453660375,25962742176372263093350481607530200,334986226631124637632339366196803278553,29856974740725743986942745207379674,36348613611995264102518327780742875,76562153354240084250884512772166755302790841949307113009741869183657230016722510346131656558438880990,180789044280397931634582743388680099554,334985658654325046490110490913550374627,289791906767859638938543304787067803365,1341088528850547207576482719799430839476078809672062696,2232716271795233558420393764532190484820142274584779415634638605124591698859459480355121403626,334986226631124637632033121417578682092,30830520495764333570149508827223789,2308629782568744379888528384419723834824430,566724052840112661798695565953540003956943988299923160755807103733364280392159555238562333030828815423215,281816538684202956582497904731738085104,34401432877147376757435356195067634,180786691055417244786286724494137726717,233962301564917944991317048532981880588,2703702151933648721566110947085,220660610242190476886619678899851106062,3238700237577439373740300345683818192551854074382008721338730374226539155809376017,389921395911903070641631218632579581387747270566843694893318503093877746177813,1022703471028674053580911097733043359101720660501758386133700152698048437958437482013875345177,87771813318772416637439407935871840534320108885727726820833746541826527208819467098002331243737356062,281816538674303064078745417750848739104,25802931511652053988789677118562527543097933824321836317357448331519456740845651498786,1227449298895696681969943485794343157480175254275577182563101417667682256850216165183253394871524552611624,25962752021862366931282220647487274,29856964820279730161315023364265772,233962301555033768375591571344690517805,29856964820279139865504664390113070,4437082995780556760637812774716,244591987909753951450929009756027131709,627197160277934770183245928629590059440462577248723869775805659999584670395005048137409067703232001840959,76562153354240084250884512772166755302790841949307113009697300365020989339044693228665771110780999529,253903155390880393044860584262595712995,568964344695422245558207282334531702288970652189729944738492769841227797666233243268358610146921682147314,2177924134394696958790757577728824579725299,204715715834672573900997489475398572020,36347989616469661018706706166716405,29857420400348812579478538015905782,233962301564954213651421278145392121847,22068687851210498055109441380161529,334985658654325046490164494525854914554,334986226591490000208748862462601467899,281815159173355286373839906644562286588,10397647096151864660438971959723442910596193854089727580159]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 47900453530259947323431417016736875792577984306096493855078028489505244630074613338807062669399518065681676310513233945263908424855107376856513374925659645090147414061567200285756713504764705610898570751428412484144061128297183560698892154895800405787056585911953215691247042165855893197780324202481204136134898561105440748806086662900310908800784685883508915680436950344755527427853982200930200927892788640190566367809329366471325018347643277086917329584395567850126117884147091114961216951575368333309374975327260050443273396840857122425612344188327188833433300711634767626611557207660812137666122029132082632897286391745817602218656122693413562985851999899875581921903953019818861344810010536767283384061373844148846143649648783994968081911869478885668376703778160679674966630753460927544513398340215008509087529025820074269137164629673103723625457626864845567543738821079247901106899087868159770723334152580045516967025705871544137596515454666859975556032530432237706680170868709425789715120489299381081586300473540728195758450569895785256943462417252809664992397055710491955992501375257724807672152361896106565010060584275278950029354783075123835239988403967229361602678854588287505861992397955591162293420091623387058586232770488379962258744425884830873506688616873603012299928238470696194434549918791747891378796928006105451799219474400423645158390787416623163208019385638282359297036483825686147053611896119146327942834462120740772747690540600395602759973401576598244451434165101709925849771715574808531525130028415135584251007301612867620717061664844757837996526554763715738005839937634749880657287933198065670286644889293315999792439713842098911883369793491904846023787866837807019181347043085696649609292030540900637637075385718769337523548267707638937791897133832653642570640360412389055630722235720759525983508891345747117051170152796381867048617857460855746028825234593153220679651247777697508114763570948845413320078255483626269575420445740409405309634127880726452657084211280536353183521419746191709852217540022888164715247064723037994353774744107446846769785899573556337134288116441490872341595278299768034076583799037120188025945570205162969124969204209563780391042569067774775289606668701297689970126211808778360460955463060530757801082036084947890252290978991730297913332203937531288676863387347873987601420779924235915927513854170129365022830369570903359075302245248511657259534762387836293330979907134972507920525252220816639607102488957789945747949593239637317265672332292841856822359023386071396487755679004283626399756489616448201223606868892135840251818672308824409089206566282758771976036211844100576121865298348936357037266221859646360205836996535090363048862670622164710894896501409829780647106881708079974288048917548336049512656624875732297000768407854001722129983939951361731522449890162326972082111101660311382329367586593538431403747296379671129074108464727917826510370730152192205075955797368202291961062708311478054110207358598920234040060668284433912919544734980623821448041259268087659410785180895806833145280998094992446636913424710876384565076687456239416749348057261852131482147192548386081624229578682998042429762819706131303862684214264613793873461783964883440897892767789795516602531443794446918201610584604205562343326608990179872452565376321063991220407944181319442893829575289215363633741695460)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85177525062568485625755760593655769542137182073093135706626048,233962301564954213651331188547771996161,2901971893276794588750624522022908462209027,8377986851080082499352015440922411786774394578943737624587693401900775867428984265485301369280516,233962301564954213651349202946281674757,34887487749443295939750941810956305,25962603507745050016945417319389202,3644646608061341673967591004179,281815158995077412426246040418568640538,265862475835275876673440246468148992028,289792231296310772607553017854593472541,212690516020761455144461021662589786143,334985658634503496242735626774791329845,281815159173344404860799685675424421983,1034939117892725422451871706699954025544491050184164471676621327976498972181126329492494719072,2249012559605909447109989055525405304060502274093612041682713425902931926930494787900040026210,37321971167507623768772767603923046,26936109651121710621469832621758576,233962301564954213651421278147269630065,265859879686846611030567468710196942962,36997412994931793837440328041502836,22068687892318255800852101250422901,4536115777825355249546074101880,54455112777958980425849,26286993318060046896774012997834877,21905457970150020451226353882208382,36835133924361464179372770690439295,3288105366537777359709937375361,3644649027684030461684249827458,4437010451524300507314308257923,3644646608061449813135206029444,76562153354240084250884512772166755302790841949307113009741869183657230016722511821907215650536921221,76562153354240084250884512772166755302790841949307113009741869183657230016722511821871182452787091590,76562153354240084250884512772166755302790841949307113009741869183657230016722510346131656556022962311,76562153354240084250884512772166755302790841949307113009340417647823867213237798884566715500213672072,3644649025913052998207131883657,5437272044353652465894066198666,5159845313771883211573554452619,5397655544949697129464526444684,5556111869978225804651614345357,5437269626206829298261298419854,5159816296010221388152397011087,40891843652658051298917663467378833,281815159094115033715935707226313070738,37322139526144040796913117822326931,2693952182761000181303219722388,29856974740725743968868964479965333,34401432943640363051731204000979094,34400957528725801118401359754041495,281816538684205374286563181407927277720,29856964820279730161315023095765145,76562153354240084250884512772166755302790841949307113009608064712466046357107505836405496522693777562,20121338862908348230984206725355675,20122567071119876834633877781485724,19960248368332926362122848886069405,17850422154415481065726518270892190,15577821583894428108483968178264223,35374988619123491063346348387080352,2003795266946496588842850655980383863052449,22068687872975737888951016173574306,2003795266946496588841817638312256127670435,16414829489969284127477428128339126327112669348,562242102431693292501546558898291297683782444453314984849996184103922865372425204918148373578666032240805,163707095806951563424863613256323665909027014187174,168093117060717445231679977085205206027005300152487,149835119494103598873284116918254779964195799454232777116510360789381690873957309037319663890528999593,16414992826172372935346372078371774988754131114,150928844989036553394220479451230097932658864034223393896097738629524662016032898834369578398630811819,147926982200271610125865502565901817423011653081029281012222379928514097760566469235839043981800642732,150108459007686801257276514891499428218449297786938187363637080303820714355163041722139182307900397741,1269244030291975666557491664586777901715683176440404143,14185319775458051328575880872549671929830288579547188425584704706031346751857664791171474937616561,593311275187,395349150094902267302111108554861827068369301098045596332668077344248674130100,384493641728903873981151328710297335707125240035641793453968928843506818226357,36537494921189267638,330041766593454182076881079,27422946905149825990960749471701176,26773830569670458128924066040617145,1022704966094734175164252641304925937832799520038286618326031746741939287642885109638648567994,10794834846150292915268020629002363706244438203,1229735796122047467318816063863919930888061195282532482931371663963937035079227201108342938368553906346172,656327396807082265141945761187183090253897490641695700556437012290780211164924201844204472222024613070491561192691901,212690516010896621932307325074059073726,150118137776354664963982383192076030000824330581127426704493209970363350755202037892568067886388877503,117320227008,233962301564937288689874613543615076545,25962752096817538832985289760184515,3644649025912530536666133600453,388070205934956382462777544,28559851264042208053654481267595467,788459602835098024993184347965002761002325733003398012769700200181810666575443544260033492450629782706381,1211817838184625030151515229955121914094232363595810344994633227783826725157116901480920938006923762211026,5279133646005376947520297605412,69453655358316969541393652000351592646782512451202582721384183414809757779060080466848440844376185126,281815159450642974103518793608595773737,3495972896744041673226151106858,244591987919674398055284643804702349631,180786691213895330479694563797010487617,1481023850745346749501718801246537436633412,15386804325570880811430448928292554869991217101139992195791198099923034056591548721832951723333974,23059569502703561583224357057891538744301951320,102822353245,69453588510942877511248355604282128134652709645926604045199772332779386816401141467223575295510550878,244591987919657471765518364900140161406,9991675835614252638611677436961386096025934280,15386804325570698663953536604727298779877937572860106205724723619142291880785325778211021310400978,8478221253777206430990607925630392408178504886082807029342108751676201871518357188533397508692457,15386804325570698663953537377763336125252252174246524647405671419663629017327090906350744092547567,69453588510942877511218691117978742701076037267511570539145954254569909814042222574871805051986352624,126048801236874839348396431445578561547844891785196955673428687158254021681167129755242643425071307249,69453655358316969541393657428105775645979172931092505003629864036840288980961519816422691215304137202,69453655358316969541393615814881832459596843599035175129136727521198636969298378153388150199538522611,8478229413857659052234515919018435598805150398950374058893611014598898151986563567169394855483892,69453588510942877268414722364607361782174143493800319798668849432265385385863555803505469351776066037,69453588510942877268414744076065994269719971292986740714898917451261946659924590249860539644859488758,4595523601084369933840924711415,8478221253777206430990607925630385824553337556999648133923416429933019338052691660431151278955000,69145754588289803814379577231976695614196646097474415587604414535384993840938541257693974845113100480715073624569,69145754588289803814379577232340990495651237427690857346392067666537060778934929023905280823651404072832831953402,8478221258750742737330101422792600621760308551943752682275977390990292104854696829575801562307067,8478221258751106987747393746993398020867837961738748133558299667150526819681522874129277538900476,69453588510942876782717856533330341106277822208691980548243389610017589344612568922782698100033165821,492563259969010265800707874850435318392011348563906059773047628211525655930534701148590397290732328966460749182507518,8440643871188158495342303505752715441411795034533307804214723100592003975122485272017980048794119370027670015]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 40668701689698854750108371416189885874232311477309728340932484296186186590320288673179215231070879013705937240033772588644620801893562494330002579402065642762392905028731606843042753911256300028137658661011508656634257779721631943580321614940710163337803373250383413940172011091443682372010172507370908260394370866269352378478082201009977565124598789869965945183371419999462551683985894554181341277323881443831196119042880296092906603959057907924044100510778913125670117883171360654140634605645310780823393211177790104415502755007780576415220586839845141763793335367923413302673321388505289099436264183113383074440436102198817562408792506404245102894463070592702862830389124860419724530615872021307607954053791484275227955475100610285313248830376892576175565836610099569434740437393757229973826812554712308432299352328037267220711660365196410912888005274130391930712366870585394183356881281602312540590430819184697761104061804293157015290156150691288438947183339025855830795151997791643107520665646410464793011158973529502503218585915653691534182894201397360935061912828468073770982494355073201067562172226434128417133241892645335604515463818198127628991681993677003487574536161683867989815024728088198470255761140579926725068246023680048101784102651738133692641672133291467560940419837442895069364718881581926918355917961615837965414546539514299779800417078140398208424796665580005871176363531680212018822822296448645639736580963891885994561950756274067984496670551807953203114077643941200028181757508877221172997568747496368131694604250060238745617376459909841289819220506297775474003058267820709458066515970271863772658653455570318967835529168347583138900887030269961768526745186839159420218279988242179808291701481673071821516274290790622908812881326858808330153280222318476277754302088238128692711186444565302096402060209999944056306268726952206969391812220998887756605066949823683191195033603245745832333255995609312105779594714543873984166952505808345519467434723492984912342711169545824094406010690434930216572552431438601481725869136564885417526856744363261346784194679094363517815214450659526999487784390812500840908282719404335209044589194172504980542598977590591306214579607303536883081560377613189827852932398816271707328558466532380370096677384650236198971911539274586869640868379514188281157269666479654798542171798450265646165930648718466464525915732212661796561851146331682919502204393511233459406998196227419874757170594888263694742538533495956759174301681156375216009621817499624110114405276107401666137055138126755043265142020829078660591323229329423620028601337649484804243910004283223662222436485538731283240524318781983488686660320836684997941747785672789109203162068754992850218805134634107352035182336527095104414455658580706007204145859156223727285786099912965162002353676360641159496428013893997238354035077479732856663924621597492154933309698564486619746287589030140256542231857777722655263808131336207703663788541193507000359386075102554173047558181555033712300830843652479270550925030650293283620391071987293888338586589879391682421835182911342178292036069943759748243951915724155964280414161032349235436092690907908311836609149850221061189831725250019653913209391464574260526948739763982720745101491779036356016586959341465355481849642038732074199862509924411259701950185686405000529987983136259426430771433949225369496801443407589399277479947105085799464628086180457428005684152)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [561516770812749880994642771810022725873171477610075100633876478495232527028492001242261253452041322501114790116694529,7339764534965310481201229432616079166930519978584232878883120492161381320038426785675937723372580810801650178,9321347339728346045431934325856712102500223215196061104179303770961779307388677458126551326838255674512742915,568963797382029457185363060870036751350294069302366568838533634790799321420196958820844080119466894137860,4660955911744899035612833388943834508284294401742473104107476234868928058925850599607993305514755008973871622,60127351070435823461898619713174159174998191230548832417480730142172960156079193851060433316737067884040276777481,5527941436736179984164276650475584546430915113031645691826239007464561990471304873098194931867852648732093868841029966346,523346077346693185235941058926930508698093208143449956878601360115594145978531456741816268516649840804933260302981644,788459602835098024991302357820219149884685994305805710411960567671189296553683136997457085847731307649549,68544527687098608882677476703882799863433712275748996757733365055354424489671738429183537292591915248588398107150,337644682622688423272246417401647569423,281815159004974887521045105129060309522,180786691213895330036846605238414875156,1481004571746467187767210688394810408147478,82523053139767097123154558482974068071324173244345951193959691301848592968722854052656114398209336971452414532123,3288119873500074831258585700896,36997412991305459100454209546623522,36997412993723310739679069849524776,29856974723800044570458016686971434,26773998929515800940641452321511988,25962722369331634455210688206871104,561516770812749880994642771810022300706848259269749915551819253528101837874347222682379887229791009873935700890589770,233962301555014423791446169010584722005,43243523518530599723453031593024086,1921986594551649649267268345641602916653676,25962742118342052648240021454494553,138253991913213185178547718289151761244,69180182182569207021742432080308427602281907919875185623263405979265571828284839083710458385514371933,3644646608061215570974169537375,38182514099434170886295244788642023477672817569616641898646187841619079696127443948964517195856801442400953277280,38182514099434170886295247772945692353684994702707529887100638239351435762536024751983093381639828071077183069025,4660955911744164777841549648162810105330683035920538504365438141462864829326772799994047273835281801688488802,38182550829008197860077978200712260187512899346468074559275405540928804146529634909112356206648812759363044350819,38182550829008197860102422632792524437840444895526386204737432956648246663859544754739323609072017353313221712740,4620119213670362479088226972097009241649635020337020311597949151324264141681877858884655148944743854693660040195488193381,38182514099434170886295247772884983950802940669229778170611154831223775764537743938409095092776052253121080040294,446097317110909466358946664,1227450119114616620814959021449012706531954518458791027545992307847902628551525335808671807154935630666602,4660951425692828078667044748537279866563170394910664082664849249492722480577609834413834098035659391067331437,40288013329350044785520,30659603742219026936685498658671206541156554256264743917361568319304573269273774136180,2308629782568823608051042648757317378775925,2308629783948037376709519607059730924837750,315253780816440706264317066198021847431539253484770851954105053051554039076327819157058917313110874984618204438207356,18724284069197120667711138645441622108173948918411261067377151269281418609599765069324047621561220,18824324472458768444223765541559177,76360514105272758267020817682215905002868515329961484881635672438744164471024413150545726027707855359604911348618,281815158995071367797147947480680504203,153389335094862812509889647782463849436356480698323301618563733526524977641013554170686850729950583695,25802931511654704434633081455909706471726508549423325249765779909956102443636272405393,14604592812841521383324442247601042,334986226591490000060922708293792308115,334985658654310536576153805993287621524,5476950207682244258469408512917,20121408225035809368855145282575254,18824324433768419273541641257098138,2308629783948037367038113050142697527188379,281815159173334733749390673818695244701,42269215117471162128203851665415070,19982861648664453842582414966661665313443290017,134831242885678234715287371766528706132179909974957,1211817838184694289374710602482055041247638282453286094920017869616348353932394950445112891454933997722542,147926982200280064620936352842047626682575609110830520207925202304020825176287398910470026714334632880,27098557114181036642074975015214001,14117814982353881293136514077203378,40891843652658051316932061976861619,33270079911960329143352216679334489570842690054254511051563493665165506307678197259188,36347989616469513300632329734069174,167493113320513473034517695310531697591,63216369120715583533289219663243418966488380447674,29938094473203659080596152629402556,47371563053654512606141,3179184780067569644867398671295,281816538377193826692149643967078865856,13732465152881297704364014811889153839608921599601142275009,3105685216098421743311342524674146689590580765408436102351509039380571129531478878126534863002935260930244412156636753153408484088772,523346077309954652229998569068156903208846851037273330045988748991739557029554482675690067515979688796857457759591371,1747805226411511062494765362158764988865487,990987332234221887005655053918713402104785,38182550829008197860106496704380942992720657586094287321628877656145042469760639421868438393786064414206171651026,348932653486757012514218377358037031892,134831242885678234715287371766528832235170915523541,388068877769407265973050327,164843095365997562055793276340720114649,20121952922279871530287079330159579,1077657967910823048332596889924566823132663720313101277,10348547683050981102456519965861136751056395232,34401432907372293261343948778249186,281816538684202956139703936592112786403,304683694895105715256171492,5137999136998210179239533680026193819444797697277043521477867544918598570643239117636040631435285258813152237,115709615086,117293223237729331958773604885836348815794350693359,13384316479394663114178746147017908212384969938068076840442951963215079494720010151300883616635889,94535326041814376957577431771858150157834095721007886644813472210546077414942169735960319751508592159108102295565653047364436248279835057141,227318352036738346320722368927036546038,180786690877116401986188172019386981368,253903155390880393044806541060623801339,42269452840646544884311788559408124,5417107286942694209589997076807566752274522240946671211899237018877500287600315351782170752063040893975374132257277189119]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1890197668410404575929574364357947796904329798486448283790046535503138147279997214800507941871479192780298482071212850407231734175103186313832351049447085196940618296088208422200504794460427559641986133798353555837082827173604804522155193965734926677660843035754489661562463546329604137371115660195242273330514633298531603623763011310734051110523708823712775612395480825953304993015533967593132599297296978838908820077071105134601870032886609128211447287927089116322137788451642381192441920351228110733066384596910405745462831447664140893262392244685454790346988688573483944824201702580105081963434716832248848551431251784921880797389016785599669599657326611002230148027327494257789265958667681749053098019879499995739072072724512208392341979672138500756451183787204377746681615152884513655168944426674624754000312512205761631144878054041767937071875749574905026427672676325156464656821333592493663629392567798088457623756509311756856141299434559687446412993700713723304259271658690102999153581531300035602028552123698993652896950316377239251000467517701913865514402669210412800039391976612792364004030264997553329701860538115265188849691315577061938105616508849509190607402986152029347132848525375439830431652063995195794931032960520001178469924425463904497721871106215638532841462551290730064983665922241281770471401773950969329968353114619187226201119521034439726816774199098698098576830995817025439872995193012017500359416631178886331681486895642264925779966526369042429593858081742987909052544088499480544112374277536697415068768426713931969366097788317531385749480236797112235031562467745591550663574351324758628933217088681526020098139419531981779802831771460271575734808313591988654257164838823141049913915786977932308897051805344454807883954697252765525558415433790598021405531272273036870257279406140160932616359680466173568416718439276850002845001701654629337904485104096365716037489757187211077603724102279022123668677346770384628897608747199788236384587798179489392977335215016688138183771666557439720789290738359558247945552000545773661083550687835004233771598183722171074620725982588844413806548613667876190348623123732593930339548527239630361888242830913355492837440816071623238173393331094188869077374757605350828368752583371639378829899238335493717150914040685097997147620464080440359425418516278456894650642615106253192237946017429834896641404426964712064738734281524393299037093560049060503557372054916863359644490658099124959221146983018529224990558034752586259660720920073513243667398677207978966992846839851922396644682371269299099868657490606539940728087929649881723078867809833612540997515647522508787765670055906937504063210430306884535059982816523402831775619052523162068051231509540691923711530070551951609336901657054008020997946437223350521943968511582410507564479330902878393842991467823341916863099148547838711413284525447808411976543979715191816014892901053256654963586194571251650956134237738519133620097760119170810669975019148978148541361259622302329288039893115542397728574015428063359813525717584031975868862333840834386599881849715651501587455599524249217000948788032946837001253773766933979293101882728491521708254491516322946427898473321956572659557216204051945814314421002051197626756592943297664101281038401030723307856258)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [790698526456914477553939215111086491743342698546853285823504864369941477072306242605448372483450350967811,522114614309592027502794761710584880166778750906966854700321413771738269174884992423652286700471253729061392876837894,18824324472457735318339504377699340,25963197755236404044468907309571085,3169277632975053034082530237454,96247510111706301878821088601100970444907757372981546545634621986680368853702850088470807880596036624,1219686991570862150468904830243320515009553,16458891953818143886143477998843836195359792146,281815159173333524528423154010167712787,213355130177186408995943037372896123924,16458891953818143886143477998843851591206935573,14318020414761881342623731065165569923802569750,150108459007690284098572179142735033111460573067594715596800200540453316931332343041561955832585002007,990987332234221887005655053918712596798488,1211817838184625031644881284334671429141729648110430500091764302625069250182995075374820108492136667946010,147926982200280064620936352841937212221000293665551461447636313406596944251304883995873666878558968859,379111964855764372962810366781238540481944876549544542343054611959795346676179137883985891760157604662881092382514198403862338588,38483127541069422151405891869875713796889588998389259550545611463406682613870770019289214130844534116904464555037,3268293491239238730687069658144,2060145019191591904061881326625,63885019202875323758544747200702746973736187870760904546506874343553388041860889793743468160068842407135595830306,14604483842678171126063670352780325,297775711729788235933144672971045411880,303082726124854930800897401726894873643,18824324424095979590810715439766574,15253305135825641783819228372794783453554190721134791524675668358859780216776016174497623734230066,15253305135825641783819228372794771934419589584475487661243494022175305619400516234401822109080627,1229688496190970283360307799778199627948849553123830641471536976959063777356327144631926595234302119910452,227315350190570389196951915093632982070,200727545178449032575235703445299698744,7185405071093244253735507937963105002767228289870637864653794576768059,27098339224645602340967028900699197,220660853759855111717377115745044274238,1053711998972627876073664464152439728554591058529754175,877157786054998457443349579475537218708819046928726010706394422338,1227448751181777804365561656904690976883658401005604085132684817813598951426969459563866776804615300750403,27098557114181479363932744042617925,2308629783298990353782503324453572732787782,4660955911744164777844533587581268825183615321181896642800010667592803002844663058941726902649457685198642256,233962301564954213651331181950702230611,68544527687098608882677476703882785042046289899275984348452583734666279255821055110999268079499530241349743910005,69453588510942875143413118449416707643290532309386875089544114953026965952307542410318686073538059427,27098339224645602340964829340572843,289791906777763158809924318839562706093,204715715527662235232439632857025092782,36348613611995264138558119378984112,150108459076949507293944706075862186517379430543344640981442033062082092209381307233515403842820512945,30830530399282434243902862874025139,278644593320595867425281739901218278747926050733860478624069801983688388484277,27423036036831769076487460338375863,3763492480381030438511077399739,25962752060549764190503218990455997,290370052970161854091564477485846026588871671232437439,25962742157029449979516414812232899,10397353766926175227010553861101001818588559773002118732996,334985658654310536871517881755730975941,28559851264042208053669874430385353,25963197756447100751516811624717540,921570136329438242433468261916099306944085352131808833627187748071,36186334530543126292360011998665961,16414992837470811285772379234982570520812625130,244591987919674398055284683396248673516,233962301564937288689856581540302855405,3307929335227231365466130160879,1229735796122047463835974768191526732670913329395217137606329363825632038981130862847000539274315815984393,3308016382314002703186326428961,233962301564954213651421275933482196302,233962301555033768375591555938642795866,29856964820278106541585164924263772,3308016379952567224983165017437,1677031148742571843706129654745170036006239,180786691055414826935007816193742937441,281816538654496022417107622021683223906,22068687892321207279888501615795581,8478225339785099276955305355771702993265118467468681872578814633712725547508407487721798142893442,27098715560835987121712994164579715,26936258217225494326579274665303429,2971915263974662859482986651833384499858603963210180989776131092613694598702964103,36348613544294680118145767019421064,265861258920425936322660413900134555017,2971915263974662859482986651854338049056024570333773450638141624992985318631415179,23059749174452319925939895052291202496931667340,282480259840117746647797676485285158285,334986226631124635123293915403310079375,180786690887019920381739585985157635472,5516518345920857878089835912597,204715715834672573900997509266607873430,225985960004830868458990729612585246104,4398207114772415540397060000086609155001910717363272435794558069397917705854116538229679017303744066464732822608340426137,9345965985625010284531800875508637121922710198890028443523000201150374415676966471092115874094492,233962301564954213651331188545892687261,332938920359500761918043806949293650521461048293788621916311786894678640663971,265859879706664532434231938141869579685,34401432941222511394496344577285543,29856964834787577866451322819485096,69453588510942876296991347927208567484355075325888046849775272121847162594983797371958780691040279979,76360477402574573772883830537881443334393421483805683544061828604980086330275205640814426641548081931289075228078,233962301564951798161055375507745414576,233962301564954216012694591572492164530,10055266896297555150934516079119143301311309078650795531640903723553478970642311529856007647938592425182862771,233962301564954217783582022648610594228,25962752060549764136460023461879221,3169277632975053031883506982327,25962603507745049926866827702443449,3169263123504034410500541160890,575683852328296256066370074203291645911583262100587049591750969869335335122256957590001621956219998674367,8478221253777206430990607925630390760665176917864693761529126401268854266787390520522721856691686,454392566466253114062878031897749275257669353756849129739627011315899106624961768224778369725522856067285605031189995,2009122807885328992732187135475976660688366,281811183622982011441178769421579329007,4660951425692828078671022909440082545386287727316955817466033025080144861757625522894563306687916909782998512,69453588551685089675232213636751152746113471308804165054819904039037592920729705415900682213333769713,38182514079275647854125134156944936116948529648048944415936658472627578677553151782929686135960842024301860330994,826535263452120696570778876589882702787998557608896825949390424859118394919632911148688043259863010221558,568963797815975158644886902781392033827062454261207101289279385040268193196349391203420138699813197815287,122767925149701813674780746209850170589098182283317822721447856107748159085207598779064127197878001151]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 50149823288676790282286452438558654603558037250457132478069128581284665455841566352133114278755718327392549062771493282670696718420334149322238584662000587754213344894222058588741553062810110546051552136494789307039208176957866417533037494596448650158305459463123141990663691018022386042925508239246169113783575826068620363445754814569774627668950398222084780978388565854420807241292351814513415080765982261177348456034394694941983711404292463881555975322993110768703891569569068325601964979880671233001500892311126791776483028896480256037548463052638910408835806049068022581770862592916281343933741429991181896729299805276710195814556086092829321144458113389659656564202764569665099876016343758473373028622110796262925256876677796498271087174983745651932364849519617699076115384119207602419677625304315262105626951187878266359269044848180741040245094624485302112725928986724117646917358170667288032025181741376444073499438236745169827557841999316186845607207136981083302160838825150249978384509468551795661724828187950327895759196495378427375910568205054251060796995325202790188605596691535338365524789800270156246622349184896809208558537988754578276469140287181150133646446291418686671560822957611697577770654658375677859413587846768152355732492739610978902587134579223870815662422157101184596248769196117971728527966110171232444652009208335179963777859907314556194223197848549154253974529878614083662575805632816121068495221238712825969124178340890850169181457345099921033198585135136107518823895454283185668240289799352404936122545556609098436612514326720596845712627207539243774810661925186833888457380716371618527941464796438964567886690036868767110924448080542336533403619221178206103652347850835719432495821543503498754079681411539544006371649972481463408891139880687071981034294821273861195758493153919634592282402544475302324697915364917008754841176394909130673088281368150108810600257800267646889782913398640510502961339429799669052215147162062510669230533609055909333987251927302021614759072367657482570640325405012481759199111086524595483020501288996786802157064668433561044468755252284589021996136114607113885026361054999232401907399692734596942362761568807469697824651585268557598617892997841732610202757598529166577569647281902018886618856699764268085419199856162749990464376735806404523961129759336363380681836519098334594220769091917518422575833658815164524322778074751688195964098430224742671819603113578669905030266878911939464220005130490485689467750806015479624042684221800262538149069193879994067874733407575885871124656506313196092805944233480240803184195763869252378070973968865454566267026872836494346305223113203427236284381214065326312750989481082809053043072233250693657512343932541219515061565133256350281749963038421165165585854279262378685261958710443428728011107070101862287953615848700755097841480928348089415780029408127355795311364322371521348807575032704287341051430338247697409649370626142922194214627112160999314550618335841773564446102776436267324466170449356829423805801769461629918467079870550009635167837113309210798333983985421019138843572177293848081992240426209325703628122761421400108145497097549078849538925558433351766053776637773181127941307352410729090543847978078771274757015855404807697830456439673576749747907928874845969339254594596087796013405102915996161584939382839507803669453606732)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [362782624996907087339231769021168352984637117910834187696570631842023106420224,8478221253777206430990607925630390760665176917864693761529126401431182900900539098774602686504449,362782624996907087339231769025187705494749086242125736343723136629691980717570,60127351070435823462028990015659603340702577863768075363693000793642477812726186761501395246147605216134963502596,4991221952191477253297823542269899635181149752337496646157037421081645742662229136300520756086656285783727621,4991221952191477253297823542269899635181149752337496646157037421081645742662229156113607194432526333895613958,7339764534965310481201229432616079166930519955546365509275409767125096685087694792315880046871560298543816199,3763492480380742175149576855048,3644649025912854795834472439305,609280023460873688146706975374743607810198944377135821064091482065630583415157299446742926412515240943114,6770976878199772746307820557024319101239284183932082798177406360445897894506893545439307248650667061541969419,29857420399139886651762124353084940,334955235183432348950657191594188945911021394093250744527408746934279262505110848558928875140402955531090515009314317,492563259969010265800941498432489167895217120525638857048551261281869537689319331247313803074852292234041575384129038,334955235183432348950657191594188945911021394093250744527408746934279262505110848558928875140402955531094914129567247,492563259969010265799873492690323015525838007006957225443732365236786531528615432342557789105861296324129509773254160,4991221952191477253297823542269899635181149752337496646157037421081645739337212035516279775560647953289944593,4991221952191477253297823542269899635181149752337496646157037421081645739336968597067718053171340248248065554,492563259969010265800707874850435318392011348563784731784719096615593308721081120875981581625396010591494040816033299,4991221952191477253297823542269899635181149752337496646157041074925040053364548562217590840026084128308960788,568963797081644032677274092558452007824335907718728995852018525059721858034245092903087208643455111765525,40888090232352581659015770458275017811403978771148772525318450553500841896650440994949369966317200136655748570646,3307929335227231365467203902999,1861975724588091038063870516174545468090308627321437523117176735188116638174731094010937744920,1861975724588091038063870516163026333489171968017574090942840050713519262674790998209312595481,30994037522090575153813840025558554,334955235183432348950657191594188945911021394093250744527408746934279262505110848558928875140402955531090514740878875,492563259969010265800440876470945204609479889717029716317395935064870995503832954445799136166077089543752989121027612,36348613544294680100126970463428125,40888090232352581659015770458275017811403978771148772525318450553500841923888981328012308551397937423064764620318,28559851264043978941092154455793183,28559851261624356414445013590613536,28559851264042208053661078337363489,40888090232352581659015770458275017811403978771148772525318450553500841896650440994949363921392828048745668124194,55317866131441511660506344839124735568387256541642733399644198077649341818072565073459938526271576666366856502819,200727545178449032575217684648743706148,2341300879505531342716954443364465496202789,35039012928741466577871919539174365612626333094048601198997656788620396277368594741006439787188067530118617640736763387420200,60127351070435823461894545641221527259008860421371464233355642878951355963982013467701878921957018932559900417580,18323786499961767731601136077824318354930991913116380682884256594476026333144757904292696676376109,112496354532402129203304231190930091179697918961329848215576110,34014232583082358616608751840467900200392389016911309017167114818950372911,23238318483541280446175275881047904752504315443,41216391921714895419078755432701492,40891873363220765341768491141439029,625545331550389955686403243880733266325431661178660059093161139493330143894708234726628887094092098720074791049600566,625545331550389955686403243861337174408571485766252233394076796515932010574347561782679673594583247418314848383114807,14986318988000527522215075146383632147490930274184392136550250011898533271840158733679638039600711,38182514079275647453599032492812056024692073132385659114157427983679327027335236599814779836228903865966158520130,14986318988000527522196982190539810729957878011903431152987864863130676206738423127800106572685190,406204658460900660623070888403445670939725330491740947858519730632659404333005,14986318988000527522196982190539810730761445125721259559175193086931607225279191685881101197352915,122767925149700321461837678104902129521207299485799412688157904411160286651881118050063539030120833016,568963797815975158644887139923590791850630681734584399082114668537196788428224544012552186905902700404729,5336623793797066159783637963425263993801038758166286698988961782020498807760700904916695052958515185018163288950299533311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 46862392135898760935355306642896782487772940758875077742493777834035745403864449181683889486892529226547009519656183380864939073372089434531082611972383965884251262289334865754802976397649668535977543441945178478122517687364938405820390293218859653009839779047930173369034412587096305728189517903319328974691877017485203097920207035944964690191170293837928311083801490691327846275640996488643768436659484746716107332983742758315789006635304964945122630503833614529819579117124339654534518947895724035669603081198129922110499854264960091738884903859784110338030843133499313256966896467632553186024859245233524737209665120087376808273244567359885142838389864140183810511644455221972095943992281149784369366879085740217007246995492448934800257991256824976300731387939991953867118502436172777102597634442797996554233219923833162510726877108677345083146910742209286321940757770952168649722033625694959446071454510432332235549025789240476285143517097713561332621159265352385354458624495326218397269282140308699382016814312633759033245675434497257259291265956794783168447053172889396236297572705730872440629574212861905093279688592169619818362310190847052498447249948731029786395345164717912590438016962054659726441294283383121898655454085357065793559157364241729153120177084964374056019294981667934203831309239703497991785167693500921881914625907115232118031877183121582715247911695606528558040201111064953487887742643704689067313340170369392790910235439985178514561681097159980160909725868842029950238544063150827558705077613514105354652990412128579282462603363046495497397456855095036458161960615803621270547208437789240502046224508563414995939198687699494729914990485651952920149289338147887861919507753768850124409676373601389879710043789602034181416202690190115601744788558329040391599893895671272461776041039352403553319614207260678039035676930350011772447546269750063466509416745247727805737314241301331707044599340479821825682980538407177331293315475317919727583215150371622998699913544591371174087466705556766487275604249303528794246703754557621163731795782642226116558577652186033854296845371847580569259646895652841901996468156454903642740133467136096279451680862855357736580404998319261253071627373717405131032654124615793755533651998641829603654186455710428010787509907058664972880815400242844178614943813111463814500105359269945822648380057479136915014113647045693379275313635843655433209502739228285351751030050827435200578285557055768243199957195480757573801968480490759825231863151250850067621622231934983589687638059120290495479337551947600027260660849933315819876457526390762881266007591636244425167286089973262847497017705061470613154865475956291556545053976118143802686587191319448601411852748399242288596218784518236737734129782125375843510515323029675126410203696496488372443331920949785990186834749021994993836983599305575955401872056270715379046935798259404529978039222323553163721135177475297111247963361135372952297460058493468208677259790429642008586930168836362452312820457430589273630)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [29208918073456638319475421128958061,620619780107341599813061331961729205515763341407972693739295262419938517058876745477917132144062742603386703719800952,48253119771932689793712356886560028471504273526910797736832500185837361827085838768234700387510333357897354944650,233962301564917944105729211209777717387,199441857328931436429230542443098848197933135079668752288275087811885498849193623419101326,10714344916158707357425031734044527918285521229471086596656166796254093820278877633633713865728310,138078580021381729039282132192640594243634946972895486789009931047748648644897604988022703114576732473,10714344916158707357406938778200706500752468967190125613093781647486246658697456310796381591806271,334985658634503496242735624572009980224,38182514079275646952932263618128724603060448166803991488276020428750944379594514523378517207863330200141007266210,38483182627592176433738434212007695210600704908669796451132173368337591354006126097055170843676733134656698950051,38483182632078227770519081699947889621901304067938090815725696343779221143730656360657316340263159652216561836452,38483182627592176433738432719795144959018851120421612163773672647612735497802437734510665087695502554965624332709,38483182627598191473482277525669808962262104278209156836554426459226877422220807367536479400736650435990309151142,38182550829014212899740331122895736614708652639827678100619608211657765212784266859012018782207997437734717333927,568963797081644042625013889911744377258922163115713725781554294242880336175820084280290067950644534288808,522115065284854447754337649829243480766660118631200355006264427411200238303133186971031236477377517462192308204183977,38483182627598191473482277526094819659102154057547359040226926653375124364641231507525005661653302610101239128490,568964344695422245558207200798807923441952463862563257314221401915867863048928447713194249229307608146347,38483182627593543565692113625451926790099876144098933212288189779713567907094221552158447595897442789824605036972,53062934981452133112476328761318689438863180449175601605521352461043795847117101701475260193927018673813063836077,4697654129345482357602817080836947450747695894877750659241455914435612953852298102818936652466994360107508142,38483182627592176433738433216571931629595969032170715450557837959926851648547586024357363602957446974764136636847,10714344916158707357406938778200706500752468967190125613093781647486197108454149662020475010785712,10714344916158707357406938778200706500752468967190125613121005567528270819193948019806583807648238,636936555415502619716620902896810228550431590545039651894170138886320015373665619514743261653475126319337964088613420002316115168574294725980419676289737215]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 61226569418151214561154577766338189415566017597740324870050032032494140814596037516603203714948352098066035351561356031995402064231688710693991026625421477605157616527201721687507920290363442030721728662753595841796879210284819530856128100111950170818452747734790041375704208984619810671895812740431085145961219358884165793617065396378653332761071317616654888174311254936557820628095453520937441125941899503100367343909734561710873538392741502232088771006222240157304821270122286230598265650471066639061708761839545721305452645901389425047483412526589876269351285830889401552062086763659678826670713431958699486126077053429189983499731929798298563845043136820101087511197482899225458755448613896344452801655520184586833537061656849191467324755163294077642237130474340646259923794681472487674592995883831729727187359482224205248376037268287092374868266839690772142196758232380860710610262404735254634901922253221354040627166927597565181332142625295411910801202209297040072146185103289588237621548340408419811588042545384072973157909942519756284020983797044165259372404044003568817474072025530976915532452491758552941344565167110474775610093569349886497178486915302390631309388903693206217651038444962505804978893262297613333810342098099890795972927767311471755937440722665192994123427363248506287028010251860238586261710000809717436374620585668191300028566965016851447750041125965048420742489193101183349592111700554918773936599036365413480951041095644411638112358513681343840380321696109352709471441781222615384165029670749258662250804098349246032587970869245385684052703126761634660579716675697329911677266230152248913600240063835145176581417700930708886349724566106011232108040403565197411768141303007572631494360498162308352303404111168286670078708660398349523960767737829525927630931095161349469025320248858387161550713737237792741514276879369658301060934526857699467793394939425875742491341954691235469144856996953144318736793524928651150469411923917583662457378196660470565349655937752978545863591993332998360273284892459266941825640846277278965526962391096019352456205795119054318486388438566066359030742110575158811792605579183228116863919584758077479406396438495911614627035732944116409369937397295634948404653365240689498152513542556472081492377776620759865028358925594492832268843800893635040139205611127350018542781214713938986778709272264950606668291856441689504517186481867111522018597284752390942859383133222898569855926823400662721802184668288821582153394336132630253004665933605434183185008956293924945795444506358179261987181595263973386737919517330317028108492180967393981871124638844585061767462111180745087202535625693268212685884599697527703317245646354241535396544529901038144336440897315801896838293607099510548625463497298660334011184016776378936392072069202775570504867599128765222692440624360713766279479928245359438361901594092069669699199049010577)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [282481152800946121508953380008020812441,281815159004974888111431009471082799771,620619780107341599813061331961231882279353554765817311491148441579838060908079397760476668167169583106374170344268450,96247510111706301878821088601100970444907757372981546545634621986680368853702850088470792487433249444,568963797815901823855887132274413582132647617668195135850354641431558390869105961161035599059240035132069,4536115777825301100790985237158,367550364733101961323340660517142536871,281811183622982011441178789212788630187,69453588510942876054098450849302927727365468628623735310653543008180914469719043871583693518013571756,790699347577275829201859800100787594338052229653142433390990599243697724980780052630084447995118334616242,15239469275305778586580023420551725266544723207839950989084953938869552608541807846072,7339764534965310481201229432616074643470467212213707860631398752067864859907418224469204797991894479632704186,697767858859940210727222481934636820011603741225448499563713536699,29856974723799454148540271345181372,2562385144975188253885250592233937638539493358812654099042634126397682828870537221376471853282841570049050747279176213181,194385382834937005431645152906445125563963297342143,38182514079275646285350742968228471501878171755873659106953526000781302965752280388636046227334243693197474767552,4660951425692827915692229366238827087631612763168171277704287841892248897186557625010714839130235351293076161,70273907754913008691764880165982291336671021272047575028607424176237005430442193108558233730384241346,568963797081644056549032377593975347528135572472114701084141146330021839084124164617834506836539508630211,625545331550389954319671926292484710264386659160821511451822834218344252912018589354414609790798934143284052653875908,70273907754908035277016199373507048837741200292522212055782484772273485809867463112388106248247157445,8478221253777206771886138689109570983888616294443318682882411911775593543270140127938645290230470,8478221253777206534743939931086002756415238996650483399385483316543718390461008079732555787641543,8478221261734560716704839681637268189334229643728245334327531621908115023600531984948118771835593,8478221257755974825426546544394210204159662922924596127948749882384403208455256008847851767571146,5084119701715686570271008768652115244999324964716809890401608321571758024748797977534996749609618392228766202732287730381,38182514079275646285350742968228471501878171755873659106953526000781302965750950754992069238427931407192168702670,568963797081644032677274092558450572207169298924349105198779739913868102552575246225673572260418597003983,190366253272380679120613456565310125446093839901392,196212259816250467596328079569903139785208435417809,194750758178919564678124394737186856765552502874834,190366253266926855923513340239038007706584705245907,5084119701715686570271008768652113752301114900772235022660065666050418133389443020847292107748258059098186058180207944404,689573290951016261588486247115392377518923588448990930636936675567524927984176522511754600134408667029948397481206485,38182514079275647620501552103095395854993030630113995216293090621203234769164183285104409107595285549403017945815,620619780107341603640916986545377234481522529058856200692309794329365633041367110658396287636225651310600123662312152,8478221253777206534743939931086002756415238996650483399385483316543718390461008079732555787641561,38182514128550852534496690630134287442604009831986205907976843316425915015556929843313274440858691070626342478555,194385382802263251499328858682500014428532468982492,38182514128550852534496685159153594706907926860639418945941168681359196423860224608210879786738609173804160754397,1712142575267279923441396526238553903219293258205755442521861162902239,6752628889271852174214933989861902404277294497410343977403626831214966870066142335701759646996879607758693088,5084119701715686570274836624306698891632101207329174639496297610176831022080987082237712361810749739632907051325144015585,5084119701715686570274836457420485018543740433827623572408728221254981046056392278748496726894240406934910338258702541538,38182514079275646285350742968228471501878171755873659106953526000781302965746297889069636523873367315106693751523,568963797081644032677274092558450572207169298924349105198779739913868102877103703404414492009383216653028,824295518709942892360221434309314258334630675953411130052326699572145363196572459035324602435437739483877,4287251065323056764399898945547844754574484220081620070337250125097120750000236776164275784770142857521717357223467918054,8478221257755974825426546544394210204159662922924596127948749882384403208455256008847851767571175,45284896247279860025886027849642706495482067412354252981609607832014423113260192416088028448586590060697092705741530999137000,69453588510942875082675060126763985865132971060101209130710417469954602352459297675949264473296052969,4660951425692827915692229366238827087521130896788267869788403629374407494116286515934441847829783430316532459,568963797081644032677274092558450572207172590536237195613468881967862484169455487980506494957486484857580,23416473988001902153862979152979731321087697645,5648984399470780252180428871552169835080580340532713311203275273756264586647371305991104514781547233846414586059291730670,2351395859370680934941572164880294821863214120424808054049726855121929775705941820400346371277029080877464861581264172255135240659695,194385382834937005431645152906445125563963297342192,18699522127440930894940317455654249653481105468484635208226370952467172276810276774641,4660951425692828103115454625453915580607568588362825873484167081533662320314626822286082552416754624958145266,4660951425692827915692229366238827087631612763168171277734220126978469397827567144592803804494084127991112435,209001779207431632375861300671783408093344074313341811611918246644,568963797081644032677274092558450572207169298924349105198779739913868102877014571721586034705981073629941,4660951425692827915692229366238827087631612763168171277704287841892248897186314156867308504820810390733693686,5084119701715686570270188549630321614799184441796992380794802667976353480094235748913040696765488972605468278338950898423,2727435635585218984300165642726873739805779768285378912505999163310646340628882168,4660951425692827915692229366238827087631612763168171277704287841892248897185827379036820864640559266108908281,568963797081644032677274092558450572207169298924349105198779739913868102471425800770438324480231205872378,568963797081644032677274092558450572207172590536237195613468881967862484169445584460192211915287291863803,69453588510942875082675060126763985865132971060101209130710417469954602332652257047383180074910065404,4660951425692827915692229366238827087631612763168171277704287841892248897186070767952064684721679828189815549,625545331550389954319671926292484710301440127716762693987365549421124383425064984447419590283425361025816254138655486,45615424231674984325361977847881025112048853092135500624588826436119695016686198126134611038128041418080671343829078994166527,1813108866101122182129921522092649287361280,4398207114772507280341699602947073587837722800840904298394124800642867209407692015144722556696066867206857227635802612481,4660951425692828103115454625453915580607635988229493750083653749071379869391310915147138903847957383983768441,38483182627592176433738431227157539529244914511280426804179321972470346713402530190129398263851172108974273176447,38483182627598191473482277526034111257124725721247658632385340007922923431024523902686203430407224226250397688704,81849756695105984045318501778322664595747835585411,2079974648880942740411711273081805215835013,1633829188361797480517665516468828936035870314958000680606394489412105928427728314153952191366,621853948683808031190804027622753575257378549389871978648034850172857648414096981807888795201651353613981579307230154,179456407869194162533709464819745268683,18457285689706824559866922478260786557420378737548036798189084244187924011544110232580690051081165,2703691271601398297290711606222,336186547877118951632289976056080162604319408800130489290986749346638431268621799368563161272123738255052899520455639,336186547877118951632289976056080466168584897785268718192397468970613961922481558116322487746570074909098890917684191,16855385051798728119056535232746962048591788739978915635846258263772028228057728663211070664745953,832357576572339752514152277021890025027119896187035782212067077998028928929012965178397047611599560677340601958651504414586187754092311481525233,251564641367569067215740312174024102787908538075602008816897672260991589885155965387686166217206138632377174627341622884221140335201495963373876434279187279041437737983]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 436100322454368959777167475558442355377671102507532750062642345519313753547649899227074195448014765843584209598658708699887051702070567120357865897478936243346088782613746342491552505988999239358411330520078812636160304880063134722103907845843755709484618642566225708877069225802054806925674032552358295286741614012619288482171790441807375988021009987844101857668272610186843239589891755757415670386797697009387890818671635022204990599877942978935723784545062216736122913522662676950419108085138504775375737945049032262727849229382770060534415260820616563049628299316107970580500240106431187279231180910650243138141659321438544134560875399577661057971693949618375512656265471456496273740604795765064985199974041572440366612266433158666101569074541772321124868495375558629037747412177819123526785220012873996970469361064081996683521325697113220875525691402518961332221657758459199014513944018227209659027079699245364248586284236883999080477691771797841110104808767873468603566539586939199181226027808043015814301333306386499526720598852797293899834902599150175190012430337235251102467086707783094225060369293241292095286287041253639695904279572681003700117334378351241248780005848086504517527712409100005850044482819482519614614920058787949294134435422989755970397677783349339756274577587850334676758882623866335662949318157289721755802652829938857807953748591431147334785875445047553345980060190778527226407811617648919414205568251717008637466175229304395847184402794898263368899450190184299173831948124252153382319596625275025428395701039002288108936388025978970034640949456667057909013190740933983329356383965798020422402640926093686319444641007807901996416702834226190563259658340234532279307185317707231101794939464849106561602783408420230741296560746864766098519003696941307408885255507710086475336590511603740414698234073586888564674151260761918548343403532879382054321797739337022288919654677765625188177415798954083866083412599945568442101326119192586177681737112100192981752940285038940060414808767336262350247878266384174815778622364000872568223002622653223998127090026832288556297336798261471202894234051906852839231133998370118141793622276425239241237472277217331990650169617692055001451626736793250894139452407520059758017185118852627133168162368199863970908293584764952621178382601154055780378224646916108097155558097135820889627583851461199490447482553035183007395640301782463598164173371203202612273881587018207040792240500903076027435353178249648655807876032506023615492781984596398695967061003255456672320337350898024675480310867218224211434998968400121179430351502960240391401595641837817476535699186702253686700610741742157064862196088995141109986324523269023255788855543239881705741637535303843940369061565134225790069419155143347952114423136466971327960413018360081973571519606121982461456274386142117185142784764913480805817959671250127202540962175112231337535102294649502433399759634242662484028646044780607881429554359053347139154322805010626433154803629854440724867535168526758401285539478720774953208311872700257093341886359632142225031866137731122495432248347091537156357869968660926338727072406366490332517447925726442529413680453934429924836738517697356)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [217345493839683755657252244925033639728848846969908691304315205964684701636930034208089236,9345965985625010284531800875751283224748837844738859717426558518416643071490679341170886214526101,38182514079275646285350742968228471500973325202824029032165679768213335820834130197918903261653587205115602904365,233962301564954213651421260540050711855,568963797081644032677274092558450572207169298924349105198779739913868102471425800770438234388447180727600,299840168737747357309642034,568963797081644032677274092558450572207169298924349105198779739913868102309087289732163011173666940626228,38182514079275646285350742968228567843610294294447849848252998190627447384558361907611973881172584234177091708227,4660951425692828058286737852575439885104611715086673586351922417926769792210608830700887497526418517428118852,38182514079275647453497180693995331720379644820773699197593728798015545604198604635474888790846723958725505295685,38182514079275646285350742968228567843610294294447849848252998190627447384558361907611973881172584238576211961158,38182514079275646385491438527842962341266126139142094378697683715009384900299699879460919799850814046659894420807,4660951425692827915692229366238838848096959752740216045929321068147187455337211133291757510774466365744063816,6752628889271852174214933989861902405712911665665044649111584351404015342142969335497490562292749085997901129,4660951425692827915692229730511495459222924167690712605253499855161299297534138810632936281205217016363984202,568963797081644032677274092558452007824335907316920904044106575701564293686193940160384519022791840867659,4277223255197434914990373929508280951883089620847319802960251378015810706824973931862272447704612836185489272132400686412,38182514079275646385491438527539398088441679837951814648473771609367454885623385208741544648614758111284304127309,568963797081644032677274092558452007824335907316920904044106575701560968669093155919403993014459347084622,568963797081644032677274092558452007824335907316920904044106575701564293686213753246822864892839952753999,568963797081644032677274092558452007824335907316920904044106575701560968425654707357681603706754305205584,38182514079275647219873598640145828514607682966648435365429062521786577365988233303253439334565081411190937199953,568963797081644046602567649400956381511990207865913315125481086943481604543406491820676919158101569021266,568963797081644032677274092558452007824335907316920904047760419095874996005619857230468458450634366100819,38182514079275646285350742968228567843610294294447849848252998190627447384558361907611973881172584234176823272788,38182514079275646952875219150032045983148836211632968042267511799473360117821803120807980015644033670139242194261,69453588510942875082675060126764161111369129311147571294446603479194454153522303144248242638105453910,4660951425692827915692229366238838848096959752740216045929321068147214693877544196236387515883840684840559959,4660951425692827923842363414499358191387169318475543248994007726804921048037315031184563306940134942365033816,568963797081644046602567649396432921459246875208264671114466029711656424266838645145428039492282657908057,2562385144524194605393028073319984877356509992818384200965472790715602332059164851666419671633329382826771238805043258714,291111202706453291542035149707978849407733551962896168474416631797159163465574158319152895259369427383774949151506844213647091041,25513084185310935551341584632159056331282292234684573449037155,312791155337426103939048904245209757453352764469725526522316107456216678305300094667836162989541867312718633949570404,2297891170954205177217217209701,568963797081644032677274092558450572207169298924349105198779739913868103039353076713313572358762033948008,670513571998710102039916191917481210613860794812704105,362233777308136082735086428895001847147,568963797081644032677274092558450572207169298924349105198779739913868102309087289732900916980805772879213,75759250501384472466544123505589188495935951604067449897974721558879411077195420024851032570902192636869436613998,4660951425692827997175658562503801112299019388802160939715420063729999673759617260704440202838766876717327727,4660951425692827915692229366238838848096959752740216045929321068147187454672597135399299574322569432673658225,312791155392479034898101878934806840642027997901935314824540298632529276686858575809540756356287788572277330791212402,4605902978599129312514919430732966881028109929248060290113857941650624289387245062595162938091124346631333237,1355839157461756461320380854022915872793979,38182514079275646385491438527842962341265905229330875420001489357142120299454025194504698037046380282518087771516,138078580021380235248194824625905359157711090307472963011706138956175432576651495946898117743808357761,233962301555014424234258105368425571715,15700944332681375481074267654834738302412662150,10422026308135995630400731568344536012483569757137398015371,568963797081644032677274092558450572207169298924349105198779739913868102877014571721585944629590479709580,2308641082385991632884276460399688366171535,568963797815901823856312239319319128249604485291438055060215085558057632118075802733234375663230824588747,568963797815901823856312150383757146512943375776829085951505362045568321200679261727087683249356843099610,568963797815922195709502346953567014293480469703430013117684720706849380691872826210012313826878770226677,401768978818643292259019594541125325896524729441016392485343731864008216482483641427802130711846350606422339420256977913089332946058285090912952866859205571346870412799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3494453774164187253323109606813439216381626782766723807939973406906218963878782782924500830819283189478472711589018756111800288559257645953139885755515465350708928689188477839962358709822208667992106161177753087613993755234819110281870401183240322164195087569395425334165877380711509366304204232892019367801278222134069491304903454981852997244301839092487230739278468561681068906102399178863966920918570043499150914064553061535238536343803958717121978347241347363705059517591658722798435161847320763246556055145128377979582251488542582327087549555980297882681510002829023883170016473554117126717598768601181319239299007469527262495872185419109022332367416570834644628826637262348086101262519656261205967958120439718534875780171980478511174397281269840091992160564990210716876320986635541164238295062206715689860682383500493172030987531968858328786469066784331727515159466049697499563486901680682999112655619739128183962151630713855167984144302088118647788941608454479501573573900901405565135232012953734966458142629433542607515747545213936939193281487059507806645547666700727297525088068566443553595624357878334599501201195592115829031336466146107046165735546847553495481205802923790066166094227134605335159582056195976360334153557783407954924138637500099890516745388255896864588525415297134194131651165163047773303377116644991938972120194613717997879431029746520398281410287764367928792937469543071719632046862488390197429027421899004299086305736922693687946889242274932706152841654124877904167504551943135530719054783396813987537265889619601178678998329701743849105771665098935727379257999070136138770405065902146228439694613368963577436229306419459948906751147129103245242270155914292237556361997519933359053790727526211841813898969536419300921292837561110380694992199328918517593016787445377507842743602800183429157907718799902569757676636528364158481687771673818104011506720202772434865690661542296115460495861895107269499413378670451799224394703431489006119470149328313644102852440192183539423111679356594081974622879718336196216541017249977262150494084569471432547453153279425593390471391603787816002519006374015214868107519112244566149767166813110256895824753045577053718293630000611296414101554231931860069878053668968043267264506113764517659040712316395791986581856015992894737266560628926729389062097879715167540881347790771910141459074130317648508103933945387518927260993319046440800313590160443085190319830637344912543780270607345403041621854411559621797491503336783694865245336588383680647249912463514144429969422352937122990374267122337718454432740762911457702118906792341485881776751495537973052160622144481636150235447965263935622538445155389446768427969254709039127477431292365676685833422173096021516666170137124651373844056038775341021045784870094384539273440257636369199247125278838836362900598283271423153507870962187880945106809130122344060667619150658102964519671480961854506084227463915158878566525777855521368177174485085689897865150533292482978597489654183186483574338473409436298488014820825741580174884)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [76360514105272211220626408800213663073211464776652510220021042547587900954508582998547744669547039191656254514851,568963797081644032677274092558452007824335907316920904044106575701560968587963517504797311318670610376356,568963797081644052570446486313872627512560062461965647490115249289242331039051046001995354501123483477784,8478221253777206430990607925630392407375035863953311891571127705505620565417567826362983279339289,4660951431707867741027427994720500809318208186395935660582578557260002155097964572501880198242324850556380955,8478221253777206482869083952768347206655437709764048889352185472359533577241164330606364530419517,233962301564954213651421258353375749953,291120323348465313965660352435650766659,69453588510942877754185731318466051975209395547807377826925638779305324123322711924190423081648498504,2562385144975188253885250592233937638539471123111140228011261628732100237420127323929642162088651804757913712009542739786,38182514079275646285350742968228471501878171755873659106953526000781302965750286140964460173738850606810570794831,4660951425692827915692229366238838848096959752740216045929321068191827073310346912550289780416575223629981521,568963797081644042126658521708353142060806642288685202018272621893685196670627514445141550891355858904915,949721224271989559229462846129897306099059977648496701395050377265376479647602439575633356445051579901782,7780116269236138469207759635518354432745884345669540943506072101311010955197838990919321040125105788095145815,25513084185310935774354483129178016439428698310597687220741976,244593529838366210039130699776166111065,34401264526974030852446775298762591,34400779250851853524535127854819168,379282492154376138064704751592154879152117955260983816297491082075278497780824985313790832780350974650514302851721058,536890516939992131396125508663674443242196111213854903396400949576567736991186451191216136982345434374565779311011683,379282492154376138064704751592154879152117955260983816297491082075278497780824985313709653618289576997579033554298724,379282492154376138064704751592154879152117955260983816296888137023689527256973105533097962630987608796020184742733669,379282492154376138064704751592154879152117955260983816297491082075278497780824985313790783256702855477668316916590438,536890516940003330119836377308896365065895589715094073725455327758274427213447021381941177286026759436453261089023848,379282492154376138064704751592154879152117955260983816297290214819746124264029302035078834488469025180012527757666153,1708136490334601448019132562783977221521595513679712496682790818273005886681117600201287978335813288581294267951634627671645388646251,1408686130870355492080703517526000483947925862179104661104380093806360670072125406919469828621856204437673311449762502599485318866796,30411923732453234848791408559276945633859564528413447413903216969581888147348407059702369262124880839460180621267190077826925,38182514079275647453497180693995331720379644766845577536938732352335873868167408710791731233872145908689658816366,612638631791,568963797081644032677274092558450572207172590536237195613468881967862484169514909102392103118897617676144,2057531178316179443123859534053584324511765772592716059697348773556928942837342149174753503089,29907312256444868466,949721224271899928152045374996387045945331484740203206257773035821508001331702120559151890295893224695667,4660951425692827915692229366238827087631612763168171277704287841892248897185827349320214112101738805245093748,8478221264718864407859069344791052532260511573012556792699031517716016299284140291482834908063614,68544527687098608882677472725114768555106990555819297812315858242155287251170823623362162843644298579684999931775,68544527687098608882677476703700659833400127798877282986882579045804493629952563147073977988920274679952004196224,4892646137836059539611004151681,4734189810446059357409242490754,69453588600573953107585990036004739148612984300318161396910940451140547552877183793406601023077853059,69453588600573953107585991845256133481678537793614802157659500658484057953510996909931351146720503684,69453588510942877632650318269509186106557025264573679004070485743888917175123339617189502438302918533,8478221256761571208496718962238004095542201661473593229514027279948514430717979657764475574003590,8478221256761449791690954854171071629173025191541928079086586521228436192442370976246650248472455,36835133924361464053129043805448072,69453588527240657959529656878158557561402278963307701847492095418797716579485714615500215854383081353,69453588510942877511218691117978742701076037267511570539145954254569909814037382887006526034174650250,69453588519092514054176889336411004001684995739724075459874571650872442389237325729169106025412929419,1022703472303587583857741902754160380384681427708717361432861735624601050092774771731597633420,1426831177462658728200181497378235018786928401840350315399198736182457903614623191916522788525761264673930958299477883471316145919963242235537293,2562385146778979052109177481647722209172498664405890868583240366344516351512206140147712350356636011692243712859619567502,7780116269235571097651343325902926901267283457088050763055621491791306697624213395186128144378614129465862031,563979396199995419810574581554810091189080566496999515280210062794504748137664593897657569835745467345612470027921296,620619780107341603094104305349624192680003136924289549210598434147179596808703742393786680127996946556972101085013905,7780116269235571097651343325880691201078790373694783451412279908417509352823812631753078435277266812638701458,69453588510942876539706384735996869246177296400134745874528391080281270379976252871405948835572328339,561516770812749880994642771810022725665668433647984164373565920912658084315490548836402039870437117759446457851684756,68544527687098608882677475212338049454248164043865884609388489514813998593671241628065435738055944244359099164565,4660951425692827927916435367168330363924006768818143473421704876620026700671021751718504797522338182233958294,69453588510942875082675064650224038608465628708745220145767649297793902720303458112462251670265505687,69453588510942877268207219320645270860721566146808808371290585915521796909198736911098014147708823448,68544527687098608882677476703700489383824721649123558219040199251492293674895250292840893850830280822839035668377,68544527687098608882677476206984507452434025978157366685944088603674094969808639307001192473804185256545256318874,690804603644631188882184399848765339957949292521054423144682079920587796392208995522993173256191422250280981692000155,5457542364940466148384213169491581542457488888442429714672407342122808358544982305250627109618901223267129253680637912988,7780116269235571097651343325895516207556095220581343954526130213257582909128697689738233409750553387377731485,7780116269235571097651342779505065262592489177594113484742263677396158416794145826427685442468208107629684638,7780116269235571097651343325954801757245601112638212298850578422078457141277505658526435692762604909753378719,7780116269235571097651343872315606308309525835724665179439482600894589519269970471654778114818650734168483744,68544527687098335476336878828242245047941190923970663281220198485716950353221434235567285713028182719603706800033,8385599903856949976716600042314555423934886260138163307644318541891218075069994168516070067371100576883517346,568963797081644055554385904772592480377453684675014088606184616355779558997742046304600905373564711053219,561516770812749880994642771810020600841912121820921384265514618413994898590549977654812921200163562002122862590273444,620619780107341603640916986545377052356321120344233625016968122103910280016158745894044451055752202156582446372595621,676028851320983259177579759806735393498498556134606004577683708095585262192704172456182397036335972932422124120942502,620620080775840645784935125687295118868049325140527578240352995941851116848683111766508754855388655273658786477352871,9247955383469784305899402784343796397667957919293470425063298485398949293659358745581368409946281323456997288,4660951425692828078674504172094951051881308003187315686747249550598008746703024677871759071735801884386109353,620620080775840645785502517615563829544908899448878484930640866421438825429833698781621617254877324688921367656114090,69453588510942875082675060126763985865132971060101209130710417472613626152456782863582585851354392491,568963797081644055554385904772592480444853551342890688092852154073328635681834907360952336576323736676268,9247955383469784236638686951306564093674956878818988483540132094270976662578841049712899533077296802930206637,312791155741088583963397917371613832715889722223155330685901823731213163507776701925931487686673095980129593950578606,7780116269236138469207759756912924496886314077839338247763977249327177629849965856858053483347808524441855919,20991059115024467975873720978245464293887807730678484069964727736228511603887144333550137257712898258255179889282858164004785,568963797248530267440306180720347894714697061336228514061747698898128174760726919858764683572617534351282,1023632800763787838954663068861722840123668357387524716979799125149879143393845806362824370879688540792755,312791155649359839414871527282175690338572343101142471006981249288714382540159928637522611802231707827564423348856756,9762306080097293731465400880737876352932284495164254043921959371717541935664667942245336502424945050949625811,453161253772615786587794701374796987040982801352607664361726641786558763945382177574515129652674137772381933450405871,43965518195762128001390535318887232476389327362211144714497838194521543240084690722052912381344842402105295956198744056244223]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 13937033484770603280104782730716799828511333837830657319014936674085140451642812770770046450957697237003424596030218758288706942637010977340298826973234456965236968745860945164103985051708808922282687959558360496202632169457611346224376084720304474127633459248261115950659844189160992429587508677165152888809621714035550805361030840087383931680994280389695515954561073104967641496749954016162977721443096823799502666395040109289178050335675092956443381646972447020527947669305223043214765407301206459805418149159503332859031432945504080421155371003272600464162066687171626598826436531777898595267988355312446809639904295709108572237284975132284107582952122116030651328890988682304204532575851908737287833756325855873450470905201317163640440530538065609143666740557965690274413538764765485222577000323228103382012217481878507710430056074622262844839683949405399622138378777580411406852261949739819417618627954695983750159094631223521343708898686839495602177024050518169461742870024827951449024469158979977844221852274497008402730934702296880265003061625143458470240466967751203811736511978488291760951538377779767103402652864165876183087976925239231127882207686011840760562362689543443967660509880364889306532494161575645118076240310254730530413510256773629098666736149725932916451675635058094767638223091231196149614298976074250376798898875751805640021287341990428535021210125315778810565007390702851262415933424247106490217128772428208607957678125777011139173798541999625347784405995999790807829867696861266869365898027138845183987371736293665833325820366462854117962759647717927447826918068954206420312417947979416525896719690143901544235799754492452061856207849783828646977770609568807671969403225027956920023852081794235707893673002454351895274880789608027676239585549657907181984021942503899432382282961219224547458061261901102042708966749605669697207433171838770515435383407955305762815708431387861225081387080097525642320735374595832565638959322763374033021881606538304209367802107331622633114125495238895013261621176858977025109117932237148503559655965871490975697364391581143854015487081646171957601926767350744739966781110885489033959547007803860290593805113066532905046065981871784695122857340672116590228998875230203459684394844789966558355230303296724897259170073839585868298247613589500228317923385146514359544214155360687555677275099272444501961159980917327351769971550027434133096918110433011087889653823737868226216171872977132374707730209222408003968061604384257386936312813037387973000967020920719844931113027325823625827336189626935519131823441154632176256515402413384683135543937397233411295757860531451212292670149572293973379671982070294012148238684030128157014611221089381529011909787205149617652051845806074202249769425458963605627972845700376418422327590399248317099132449862473635270070514464125559466788985809330140019823959069423294075377591039401043242672199699931094418500458441828248473187638368968776578632291124554700538282233317664270338058417387499770742958630375607239160298903004145155516380104885295011641508144071039016260218319406076624551182469319050922759372011295086426385359798428323729927916137987653022174264570200368912844880658604706881722086969274217646573092469661905465373297133243946921176941493817853729793628549543611312513831026901388584)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4660951425692827993105565620818335275366453038034607444670053578888258994766565607136577923215745720426539042,100895417901870202218112655833725915846283242413629622973039384525301518977001523925320757988607240228,568963797081644037153426157610486720695710369910544124304628428793196823937112070781303129980742972581926,1257883702847659410451693938731,55317535860920754644653471095923910589861992765280165522396093647981002511480879984430181650555645343581459294404,2063074765181054053554662801020372241326133215921522131090298927028169868129348981716868039845214492394161455058372964790494770080112,51971345130623693421475746705273327585547109614967478974601132216564057152792196583059797528543523947881086323717257051897729997684200343869762878679452,3532849026162683606860861286981081980929719773454022701651629695579354989522108615314026849117344876029439329744037489523126731742764288630917855097272184336994250176702892,1799513704404315635602292557141670368996193470393460323037612656036330228743550820534103879327417347508834650917330612700887757634963570674200551478722477233379014972849504126291676031454522521455070650610617214388251135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13672473469873141842380674368389548578721336449012862759715465126033623275110115538841839656425276809480476300979586682078813775780390173057852944220724188049388903710525247386916621564721542142881884857451712155876467080104609188977865504036935463369406791200987802124467609259963488562850914391640135463858026516732110221679010339250626894770811976293872427569485172614211387922458940608081677720168822203866360946184334095026810428760853143524558007398036203589652270650744031521851737884800281884913904847940766513413074066969250483656500266312337268363425274235242051224643269395208867739933895919939223450020633564709329413641399366446179896363202116664614080036685641433289099849717264460725000330188709161866533144360101369811150773947801514364941205302229952354175486071559518332969947667147304618893997719682661245622838171173303410220806363405476443530297545916702993129642082305346982330427509067896436282730940326064448265588051529053268439956210367983256748586646363335315336712234664029959634637047018734307639946576076896499624040841732910428521851900471075556232763099280913278267414278425548657663758880752947709769486296698430057275647995171081340459411659371669162157800157032837540139725045530530194940812092903857104674861568006375717880752736919292644061488170993507055959580663944884169667805709974465904813141833599007205640483582641476695933122328594621540870050977978309323999704018165100312535215166970071212704772092428101511096715986269085161137664001766656064289918108807944442574475106127385572597028842272492054347109252632249206876995120284723266948244153569032693562925497843313936278742021785057056277279371435918012234429865593712818427521133026146210720963836895880818942327005881854107379532563146973802875496962950481775837712858751137251646788738229991461894415361156300833657756059346863982082164398357516947640697562836714869069005439227339113222243308057260727866100639884035585328194616364522769621796938256075320617877981805521994744307362324792138153328232457877364657195288401936104248230845958823764489927884175763539012929418471065586045066165745380289075142657321270869107353364380994333563136079653894312555824719723344765317376114576595741735729470748082390327541659095118355647787199006213321736713951766354539994572882561223238522710647816214551396668211353092211940748916358422942029182341124521739932653278086881530734465250684533453160456963780018703275204025970995108139188459536166170989678579916071395040877813240861960172975831874134851678139491321637231344387794197640199612402059478761467195082707748707269962408676348560018819123834532699834279053563754224461533911148952437835468606266069636415110863381796166561116125754862492881727755592436611192758588055639072588)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [454392566466253114063545556373931078720984788680109350375978839858725486626813045436110007845479216783552848561547977,563979396199975259373197340096433410721385179643218266503765762336229171708587996719170110886878887016756467915139798,68845141137692292404003648260929824702695646421241590660113580764614032060415011685776778137922762739043031689983,8478221253777206497690471375144820223684763460017667345185524348788949684245030908390111059225453,43244315817086017440592291198675822,148890736269138178853043160490936642417,826535263452120696570778876594406162665495654108318952508919912184833895365199154204635002736019014527859,44866987882458292791203556962347892,217345493839683755657252244925033639728848847549728066466111407644613376725787433363581814,3268310416200407090720854354809,233962301564954213651187066761820810107,8478221253777206497690471375144820220872523796863508239592777400019884435237528821455704150879123,8478221253777206497690471375144820220872523790876101094570743509561525765828516350453102952950678,6752628889272553057208675670889149241926512765692621585762906175619641179070428152931644061640069720194526170,68546619364560820774900821146841938761372345101652678945018572382730649608922194226463723370892746230588856445946,6752628889271852174219410627623832936793942230293397543513512546025182477714159264809183987164287884224211966,10128658852009971697097242175102565478940837834659608435055366208595555046996819216011786657471585066567183359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 351479313725620938440099427037848441755199298142909937319254001551406318640191008915543777555225841735684193919734654966369921361794213160896448646994185580817556852571467214764892948926450721502276477300530731178558978527686587371103406287941891246162154239309195783305167658662580672408862438141645450348712862099208547414326091410007234882474246981211975220726756441671293038154311144276360705961796694389547967762170464982263343148503935779604410042842636962947586590965449192060189306185377217069553473460258900370769682795704113279804004547277242334687264202332951001568761482350415422055268613393552584046458361611931509683940051187955072663388651452666320919337470322914518009252958996729980162568154199632324122999852858807090102427173989653278297402851724904693676575423356641380914176882371558455948628788047588822575078769219969711860641025756028345205728197845541566795661325186113238355275320053598551575897222464420701240290755678601448220429990438267532592462926726338543844902260582858275903546489733846942910612385311233155038664066874946087455067526697742007285403635365708233680511642293005221421428984462908579579779507617335603620547072282173273007834496526062096834528993793972051738742434817336092258659563108436567678861088312767191713548072724669809821473667174534976024292101801647644254317999116018951639458561130862586523473404939682977708811668894478055613498659606087934502851485123816811806185364057500667901381684958533339028545829324569206313522036333895353517369269558824286379710919260814241474775845219236148452839935827726519214785279216211290160748991041665548978113251885743967226464232869221958679634771064912821622542217641649068921218863966733689665339778701882203226612904849387218599099651652223087830581848757437601547046268722590304013414617261865593948750825232218253269420381294775378935919967099965638232671384968110376180650792556346401942784824711715761515472462142036245327641437893115245938243434985989829592632219369531671155165710451135748707609807628713726834430278089553717674007670281621518496721439215346972153726366005546888360271531816616169127663781482071505775997704288691650065277526931852770688036226037426565948391059613536386231769505654021942902479999968304815659769585919265412798671558930895441461227915905375196917544541812692239566658975120361661507590881999068123585337936842668767093125404885144523750091129160779890103684862703644751295805582851037391953660909187784481987758990454205317383857470973050684656064260400856572819989833964259352153750729078056875731321703619800014430603076771726206381813661435854501732662010123498280097573497546138062306122954232302489366466162709483093742662156149120075941131227001523881068479770756933339680262298033630165080659350462649647446877135819367459048273694760106737978232154163011157261422317646991853685)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4660951431707867741037375066517900355230453698387907626384538524906505749055926922644806062481858314805292063,2562385146177715448221164853871747568894052386732295197540722013291783849438661521010159279871349978376986224989921455148,4660951431707867741027427994705675801847011391093125327232871076138421590913517212270051500691869365352639533,7780116269236138469207759756927749503142763041630609382235239104418813824291841880986908841798122815063436341,69453588510942876236231070189176216362572130936366194582690025103623618371065946833704271137216769085,11782338434119162398612591704460472115042660359125228864548547210858000197197057022519514874620994,16855307644431323844300768256613158387224083599722279193172771029435772045926078328824049831095363,69453588510942877450399127830256885687235822701065511234194299511211224870975089560466140763246406724,8478221264221176898761914965589168987057172971993051163027170254593916001912851600644908169407558,4660951431434628286654366310678948858585928882201466124442411510375329602638716623161963943293386008618445898,245252869924484385075788577840875220044,127616192178645651825556734549362650191,30659603749456695229969799513226594654128575605064408381208330629872262456747075316818,1034939117892725394408033194046675948279097245039063828151083252876320514878899574062186605931,1034939118256998089917843415537529993635988920865409183909388395205842666340682624507976985965,69453588510942875082675060126763985865133372868193017042659775630842588389674915136217637709341109729,4660951425692827915692229366238839752722656920919100123346850095508552384791587225903492729120918103696453119]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 65410011812124278190904002138105835059810817093635404154025406810404268554580228346072031169320557596882995887993642703928669212907602776354458970715245917210567121191558805170311733264791635442774501540676365996278187403447122042911049410996096895133741001859437675959613956770694027747259273658249351540981920541788517962633741193585088562846441699779383448796907633154338926158413246081691363652362327469241665537843941577392411977249394561718249783824320226491554582830966540505893015889688853477760947289865242498269653424671917775440053442386160415566301346229904748179196463204086926494961370535892371145345594378106052295708036788581489367437805686020158726983941811174217170147871360547210386283266411603416567403453440026129776597019889827000160749538303506423370820367324583181188890500741522701097667370242333549581501116952537620115711917273663463289226005194504035946803818750220300330237597648445371336483906895909661483692387308577012877563946018137659341926053716419488220211835361780096787816362649913202158187626080738182842011291458310842059312423337771392222137830495129908837266694428000240846052361106227776276217519747589702423635311704348871272931564180690663586214008209617749761921551649981516536639472329991637732053877041375695993984557884297264777774620244794880055031178603239140143452924647252354005276071601138340527657776160053561593471535254885319021878518236506111336219617802939964998729756018141948443158478454253285014265089648792327518759237819936400439557516676888675271513083988790853142304166594275657748520097025719516565356888533205653647570329569094427394570722454615007014791748835306153129993999642352878269106515597884240550961883984694979396608750661859543300404109601840799441658568496225884496830797822421601287842843869968002235124409562331156365764799272571210612432516791883810743792986229488101412422903145137919540358560919813334537733221754032450905178912838219501361906875295642562405408284995389693598409460158498757361736571133268817057088632474755244320645463628655076655082389795024066569075471876094859375614582800222117530206178458144112500257246123697235174740237393407305253663510547947951590602684979370189956305682177634652564690507516802019429308816567078659621450075332527009817908281782559607147753871848689468094169605659379215199785847787483205721142665262265589508512694848923256043085537576730645848749426160402539722174859993945963930771895592405996621046610066022722202441788987928104048791912536796533139108957951809402849314396527601440790087489840763448858870788073503116191292485092837995700189906598066810017481515181492001277190237679425932653505211346644016954809093469671043395743359116275123304274149049671715271522006411641283228015318505727172481418941045736938085024588941612833942792870855836271856412016175011569959979004737066779303960707085084804552463402475995554489895518079431663058848064607922717569481126209043309184664161975143837)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [126335341539639330372074364507650872592663237919807596209849029892126017532275794867498666]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 171 s15 11776 (Replay.Compact.unpack 171 11776 79313529129186452680395528414012596168096019819265700314794668144685607675667311149936867191888231954471400005524782717980285998207708992988962424515816757995862720848755506411624846174043924850839761637296031277309337025791024504262041738302453653328183151232216266539939283594088536963853375934837428128127884743685387644792462719599665653022904345287865288847732701419355120402767301339207726398303597482056291955318483507350818297745837933506169594411763885085902804590073672321368560539413678900872326176002353462434109256394300886569286566462431290915597373048589343314198323319150304935153884429405253037539029683674941204869491482863921836105605649063660594529201853035846009421679563947888147749918605919909392036273945212990614346617009775039085119294678555027146196616346981299895695487826179539286938741764576589848110091416608125786398149214574653191607467676836498998253011517268973867528976784528083110188667296309879675221907257220)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235110406658242114929647406712631182668177932413594501128 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11946
  rw [show get s16 11946 = 32566525340634699967235110406658242114929647406712631182668177932413594501128 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235110406658242114929647406712631182668177932413594501128)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235110406658242114929647406712631182668177932413594501128 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235110406658242114929647406712631182668177932413594501128 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b39,b48,b49,b56,b60,b61,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
    exact eq.mpr (j6.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b39 b48 b49 b56 b60 b61 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127
