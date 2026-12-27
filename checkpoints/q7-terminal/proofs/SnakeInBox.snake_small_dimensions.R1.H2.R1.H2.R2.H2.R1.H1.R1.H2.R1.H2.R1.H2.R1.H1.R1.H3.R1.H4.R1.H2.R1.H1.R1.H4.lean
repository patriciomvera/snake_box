import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 18143619719177)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 17043571204103) (leaf 25839664226311))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 44535522664463) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4342031) (leaf 44531361898509))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44531361898505) (leaf 79715733987337)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656713) (leaf 79716807745545)))) (.fork (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933971894293) (.fork (leaf 4325653) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 4342039))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143619751945) (.fork (leaf 31338296188949) (leaf 48930482233353))) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (leaf 4227353) (.fork (leaf 4325657) (leaf 4342041))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 51131384569883) (leaf 703197093815532109814848192524))) (.fork (leaf 4325661) (.fork (leaf 34636831121435) (leaf 17044242358287))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 30, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 18144022437905))) (.fork (leaf 35736342749209) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 713101823203226734181224775704))) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))) (.fork (leaf 31338833174565) (.fork (leaf 57727112241189) (leaf 57728185999399)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 25841409253391) (leaf 96210421899279)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 96211495673895))) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060085868192602603558) (leaf 747749031476021552104815771662))) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 4374831)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 757673105447744465411428859922) (.fork (leaf 4276531) (leaf 4358451))) (.fork (leaf 4374835) (.fork (leaf 762606125262424593148619816980) (leaf 30239992635415))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 31339772813353) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 68723570860077))) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244527))) (.fork (leaf 69823350956091) (.fork (leaf 69823350956087) (leaf 35738356146207))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (.fork (leaf 69823216607263) (leaf 70927023349823)))) (.fork (.fork (leaf 35738356260897) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 55531042021381))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 802244386511778662864833232900) (.fork (leaf 4391237) (leaf 807196751205625974773244248070))) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4342091) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953849358))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 62129856716879) (leaf 4211023))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434513) (.fork (leaf 831958574084535202057401466896) (leaf 4227409))) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 51132995625029)))) (.fork (.fork (leaf 64327403610181) (.fork (leaf 117103961743429) (leaf 841863304062557166928214392852))) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65426781003799) (leaf 65426780905495)) (.fork (leaf 69826975096919) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865689) (leaf 851768033450251791294591041608))) (.fork (leaf 4342105) (.fork (leaf 67626206978075) (leaf 50033349713947))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 47, 59, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 68725718556701) (leaf 69825498701911))) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 4366867)))) (.fork (.fork (leaf 124802288083011) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 881482221023039860632889884708))) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 57731273482279)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642281))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089897) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084186193)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))) (.fork (leaf 67627683438643) (.fork (leaf 68727597867123) (leaf 66528306159701))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975260759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243630683) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))) (.fork (leaf 70927023824991) (.fork (leaf 70927023824959) (leaf 69827243728959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4325759) (leaf 4358527))) (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808577))) (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 74225961426947))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4571525) (leaf 78624276406403))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (leaf 970595771292620742025836265480) (.fork (leaf 4456841) (leaf 4473225))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4456847)))) (.fork (.fork (leaf 4505999) (.fork (leaf 4571535) (leaf 79724190736521))) (.fork (leaf 79724190703633) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))) (.fork (leaf 118209782145159) (.fork (leaf 1005271995260933923337441165334) (leaf 4456855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 122606352326811))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609)))) (.fork (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 141302345244833) (leaf 4538785))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4456871) (leaf 102816082665643))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4506027) (leaf 97318390292525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 105015105675311) (leaf 131404458745903))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766673))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 101717107974323) (.fork (leaf 4473267) (leaf 134702322573477))) (.fork (leaf 134702591025317) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 122] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 135802505322675))) (.fork (leaf 135801968418871) (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 123, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 1084509830362490931464203714710)))) (.fork (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (leaf 4473271) (.fork (leaf 106115288719541) (leaf 136901614297269))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015642808479)))) (.fork (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 106115691389089))) (.fork (leaf 106115691323553) (.fork (leaf 106115557171361) (leaf 106115288670369))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 1119166712108040132263515553860))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912724066501) (.fork (leaf 4506053) (leaf 4587973))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462))) (.fork (leaf 114912858284231) (.fork (leaf 4587975) (leaf 128106595147973))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 128107668906181))) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096))) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 123709622460617) (leaf 136904835801289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))) (.fork (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979))) (.fork (leaf 121509793849541) (.fork (leaf 130306960629957) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4587981) (.fork (leaf 122609439695047) (leaf 113813078204559)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 1153826010967304756176192946258) (.fork (leaf 119311441764563) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4587987))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109, 97, 73, 41] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (leaf 4473303) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 122610245001371))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890977997)))) (.fork (.fork (leaf 139103322218715) (.fork (leaf 139103053766861) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))) (.fork (leaf 4407775) (.fork (leaf 4489695) (leaf 4587999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141302345490653) (.fork (leaf 123710025212065) (leaf 123710025179297))) (.fork (leaf 123709890961569) (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (.fork (leaf 129208120270947) (leaf 133606166782051))) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 135805324288227))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 127008828350631)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440598833875863278518376))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 130307900154029) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902751813742))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4489711) (leaf 4530727))) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716307)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 138005018599603))) (.fork (leaf 133605898215603) (.fork (leaf 139104933028083) (leaf 136905641320629))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575382764907675556429942))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407799) (leaf 141303956300021)) (.fork (leaf 136905775554793) (.fork (leaf 141303956299961) (leaf 141303956185273)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (leaf 139105066770555) (.fork (leaf 138004481400955) (leaf 1252872095844639916863203786938))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4588027))) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 1267728283084220674327277207680)))) (.fork (.fork (leaf 4489729) (.fork (leaf 1089541) (leaf 1105927))) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875))) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227)))) (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 117107719839761))) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 99517546799151)))) (.fork (.fork (leaf 100617058443311) (.fork (leaf 117109733105711) (leaf 99517815234611))) (.fork (leaf 100617461096501) (.fork (leaf 117110135758901) (leaf 138000991215671))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 11677319179)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 105562780467216))))) :=
  ⟨⟨⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (leaf 10201751576) (.fork (leaf 11678146606) (leaf 12215017526))))) :=
  ⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886106176) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 95667712540696))) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216))))) :=
  ⟨⟨⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 11677319203) (leaf 12885426211))) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628))))) :=
  ⟨⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 105564793733166))) (.fork (leaf 11677491246) (.fork (leaf 112161863598126) (leaf 113261375242286))))) :=
  ⟨⟨⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 136351119769646))) (.fork (leaf 138550143057966) (.fork (leaf 105565330604086) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))))) :=
  ⟨⟨⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (leaf 117660629778496) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (leaf 14227767363) (.fork (leaf 16643981379) (leaf 16644595832))))) :=
  ⟨⟨⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (leaf 117661569302606) (.fork (leaf 136353267253326) (leaf 138552290541646))))) :=
  ⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187))))) :=
  ⟨⟨⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629643) (.fork (leaf 3022859) (leaf 3088395))) (.fork (leaf 3285131) (.fork (leaf 3514507) (leaf 3530891)))) (.fork (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940363))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940491) (.fork (leaf 4137099) (leaf 4169739))) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 21543125008)))) (.fork (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 28925100048))) (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 30938365968))))) :=
  ⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280543248) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 2236563) (leaf 2302099)))) (.fork (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779))) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3137683) (.fork (leaf 3285139) (leaf 3530899))) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4137107))) (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 21543190552))))) :=
  ⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25703940120))) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 30133125144)))) (.fork (.fork (leaf 30938431512) (.fork (leaf 32280608792) (leaf 34159656984))) (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2302115))))) :=
  ⟨⟨⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 37 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3088419) (.fork (leaf 3285155) (leaf 3514531))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))) (.fork (.fork (leaf 3940515) (.fork (leaf 4169891) (leaf 18322145326))) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 25704120366))) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33891401774))) (.fork (leaf 34159837230) (.fork (leaf 19932823606) (leaf 21543436342))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 62 0 (by decide))⟩⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301532726) (leaf 26912145462)) (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 30938677302)))) (.fork (.fork (leaf 32280854582) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20335558720))))) :=
  ⟨⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738211904) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (leaf 25570050112) (.fork (leaf 25704267840) (leaf 26912227392)))) (.fork (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776))) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144))))) :=
  ⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280936512) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243))) (.fork (leaf 2547779) (.fork (leaf 2629699) (leaf 3022915))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩,⟨(endpointC h 32 0 26 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088451) (.fork (leaf 3121219) (leaf 3285187))) (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707))) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4137027))))) :=
  ⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322391116))) (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036)))) (.fork (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 22483140684))) (.fork (leaf 22885793868) (.fork (leaf 24764842060) (leaf 25301712972))))) :=
  ⟨⟨⟨(endpointC h 32 0 61 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩,⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 26 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩⟩,⟨(endpointC h 37 0 41 0 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 28925591628))) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 30670422092)))) (.fork (.fork (leaf 31073075276) (.fork (leaf 32281034828) (leaf 33891647564))) (.fork (leaf 34160083020) (.fork (leaf 19933020238) (leaf 21543632974))))) :=
  ⟨⟨⟨(endpointC h 37 0 62 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 38 1 (by decide)),⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩,⟨(endpointC h 37 0 61 1 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 25704382542) (leaf 26912342094)))) (.fork (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 32281051214))) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18322456660))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 62 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859327572) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 25570213972)))) (.fork (.fork (leaf 26912391252) (.fork (leaf 28925657172) (leaf 30133616724))) (.fork (leaf 30938923092) (.fork (leaf 32281100372) (leaf 34160148564))))) :=
  ⟨⟨⟨(endpointC h 41 0 11 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 24764923990))) (.fork (leaf 25704448086) (.fork (leaf 26912407638) (leaf 30670504022)))) (.fork (.fork (leaf 30938939478) (.fork (leaf 32281116758) (leaf 33891729494))) (.fork (leaf 34160164950) (.fork (leaf 17517445240) (leaf 18322751608))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩,⟨(endpointC h 42 0 62 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩,⟨(endpointC h 42 0 61 1 (by decide)),⟨(endpointC h 59 0 1 0 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20201799800))) (.fork (leaf 20336017528) (.fork (leaf 20872888440) (leaf 21543977080)))) (.fork (.fork (leaf 22483501176) (.fork (leaf 22886154360) (leaf 23959896184))) (.fork (leaf 24765202552) (.fork (leaf 25302073464) (leaf 25704726648))))) :=
  ⟨⟨⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 21 0 (by decide))⟩⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 26 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 41 0 (by decide)),(endpointC h 59 0 49 0 (by decide))⟩⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 59 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912686200) (leaf 28791734392)) (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 29462823032)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 30939218040))) (.fork (leaf 31073435768) (.fork (leaf 32281395320) (leaf 34160443512))))) :=
  ⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 21 1 (by decide))⟩,⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩,⟨(endpointC h 59 0 38 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 19933397116))) (.fork (leaf 20336050300) (.fork (leaf 20872921212) (leaf 21544009852)))) (.fork (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 24765235324))) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28791767164) (.fork (leaf 28925984892) (leaf 29328638076))) (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 21 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩,⟨(endpointC h 61 0 26 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 8471527))) (.fork (leaf 8766475) (.fork (leaf 9061423) (leaf 47380054034)))) (.fork (.fork (leaf 76781609667) (.fork (leaf 47514288148) (leaf 9667705))) (.fork (leaf 79332057797) (.fork (leaf 9962653) (leaf 9979039))))) :=
  ⟨⟨⟨(missingC h 4 (by decide)),⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),(missingC h 8 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide)),⟨(missingC h 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10257601) (leaf 10273987)) (.fork (leaf 10552549) (.fork (leaf 10568935) (leaf 10847497)))) (.fork (.fork (leaf 10863883) (.fork (leaf 48185458718) (leaf 91413127887))) (.fork (leaf 91547361999) (.fork (leaf 11453779) (leaf 11470165))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 2 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide)),⟨(missingC h 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48453926946) (.fork (leaf 96379790035) (leaf 96514024147))) (.fork (leaf 48588161060) (.fork (leaf 12076447) (leaf 98930238165)))) (.fork (.fork (leaf 99064472277) (.fork (leaf 48722395174) (leaf 12371395))) (.fork (leaf 12387781) (.fork (leaf 101614920407) (leaf 12666343))))) :=
  ⟨⟨⟨(missingC h 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide))⟩⟩,⟨(missingC h 17 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide)),⟨(missingC h 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12682729) (leaf 12699115)) (.fork (leaf 48990863402) (.fork (leaf 106313114331) (leaf 12994063)))) (.fork (.fork (leaf 106447348443) (.fork (leaf 13272625) (leaf 13289011))) (.fork (leaf 13567573) (.fork (leaf 13583959) (leaf 49393565744))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide))⟩,⟨(missingC h 20 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide)),(missingC h 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13862521) (.fork (leaf 113695990497) (leaf 113830224609))) (.fork (leaf 14157469) (.fork (leaf 14173855) (leaf 14190241)))) (.fork (.fork (leaf 14452417) (.fork (leaf 14468803) (leaf 14485189))) (.fork (leaf 14747365) (.fork (leaf 14763751) (leaf 14780137))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15042313) (leaf 15058699)) (.fork (leaf 15075085) (.fork (leaf 50064736314) (leaf 125777060587)))) (.fork (.fork (leaf 125911294699) (.fork (leaf 126045528811) (leaf 50198970428))) (.fork (leaf 15648595) (.fork (leaf 15664981) (leaf 15681367))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide)),⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide)),(missingC h 29 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128461742829) (.fork (leaf 128595976941) (leaf 15943543))) (.fork (leaf 15959929) (.fork (leaf 15976315) (leaf 15992701)))) (.fork (.fork (leaf 16238491) (.fork (leaf 16254877) (leaf 16271263))) (.fork (leaf 16287649) (.fork (leaf 50601672770) (leaf 135576150771))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 7 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide) (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135710384883) (.fork (leaf 135844618995) (leaf 135978853107))) (.fork (leaf 16844773) (.fork (leaf 16861159) (leaf 16877545)))) (.fork (.fork (leaf 16893931) (.fork (leaf 50870140998) (leaf 140542812919))) (.fork (leaf 17172493) (.fork (leaf 140677047031) (leaf 140811281143))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide) (by decide)),⟨(missingC h 34 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140945515255) (.fork (leaf 17451055) (leaf 17467441))) (.fork (leaf 17483827) (.fork (leaf 17500213) (leaf 17746003)))) (.fork (.fork (leaf 17762389) (.fork (leaf 17778775) (leaf 17795161))) (.fork (leaf 18040951) (.fork (leaf 18057337) (leaf 18073723))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18090109) (leaf 18335899)) (.fork (leaf 18352285) (.fork (leaf 18368671) (leaf 18385057)))) (.fork (.fork (leaf 18630847) (.fork (leaf 18647233) (leaf 18663619))) (.fork (leaf 18680005) (.fork (leaf 51675545682) (leaf 18925795))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide)),⟨(missingC h 40 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 9 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18942181) (.fork (leaf 18974953) (leaf 155442799363))) (.fork (leaf 19220743) (.fork (leaf 19237129) (leaf 19269901)))) (.fork (.fork (leaf 19515691) (.fork (leaf 19532077) (leaf 19564849))) (.fork (leaf 52078248024) (.fork (leaf 19810639) (leaf 19827025))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))⟩⟩,⟨(missingC h 43 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 162557207305) (.fork (leaf 19859797) (leaf 162825675529))) (.fork (leaf 52212482138) (.fork (leaf 164839187211) (leaf 164973421323)))) (.fork (.fork (leaf 165107655435) (.fork (leaf 165241889547) (leaf 165376123659))) (.fork (leaf 52346716252) (.fork (leaf 167389635341) (leaf 20449693))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide))⟩⟩,⟨(missingC h 44 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))⟩⟩,⟨(missingC h 45 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 11 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 167523869453) (.fork (leaf 20466079) (leaf 20482465))) (.fork (leaf 52480950366) (.fork (leaf 20744641) (leaf 169940083471)))) (.fork (.fork (leaf 20761027) (.fork (leaf 170074317583) (leaf 20777413))) (.fork (leaf 21039589) (.fork (leaf 21055975) (leaf 21072361))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide))⟩⟩,⟨(missingC h 46 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21334537) (leaf 21350923)) (.fork (leaf 21367309) (.fork (leaf 52883652708) (leaf 21629485)))) (.fork (.fork (leaf 21645871) (.fork (leaf 177322959637) (leaf 21662257))) (.fork (leaf 177457193749) (.fork (leaf 21924433) (leaf 21940819))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide)),⟨(missingC h 49 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21957205) (.fork (leaf 53152120936) (leaf 22219381))) (.fork (leaf 22252153) (.fork (leaf 182289621785) (leaf 182423855897)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 184571601691) (leaf 184840069915))) (.fork (leaf 184974304027) (.fork (leaf 53420589164) (leaf 187122049821))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),⟨(missingC h 51 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 12 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide))⟩⟩⟩,⟨⟨(missingC h 52 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),⟨(missingC h 53 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22858435) (.fork (leaf 22874821) (leaf 187390518045))) (.fork (leaf 53554823278) (.fork (leaf 189672497951) (leaf 23169769)))) (.fork (.fork (leaf 189806732063) (.fork (leaf 23448331) (leaf 23464717))) (.fork (leaf 53823291506) (.fork (leaf 194639160099) (leaf 194773394211))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))⟩⟩,⟨(missingC h 54 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide))⟩⟩,⟨(missingC h 56 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 16 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24054613) (.fork (leaf 24070999) (leaf 54091759734))) (.fork (leaf 24365947) (.fork (leaf 199605822247) (leaf 54225993848)))) (.fork (.fork (leaf 202156270377) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),(missingC h 58 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide)),(missingC h 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 18143619719177)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 44535522664463) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4342031) (leaf 44531361898509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 79715733987337)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656713) (leaf 79716807745545)))) (.fork (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)))))) (.fork (.fork (.fork (.fork (leaf 48933971894293) (.fork (leaf 4325653) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 4342039))))) (.fork (.fork (.fork (leaf 18143619751945) (.fork (leaf 31338296188949) (leaf 48930482233353))) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (leaf 4227353) (.fork (leaf 4325657) (leaf 4342041)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 51131384569883) (leaf 703197093815532109814848192524))) (.fork (leaf 4325661) (.fork (leaf 34636831121435) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4325663) (leaf 18144022437905))) (.fork (leaf 35736342749209) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 713101823203226734181224775704))) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))) (.fork (leaf 31338833174565) (.fork (leaf 57727112241189) (leaf 57728185999399)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))))) (.fork (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 25841409253391) (leaf 96210421899279)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 96211495673895))) (.fork (leaf 96214716899367) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060085868192602603558) (leaf 747749031476021552104815771662))) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 4374831)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 757673105447744465411428859922) (.fork (leaf 4276531) (leaf 4358451))) (.fork (leaf 4374835) (.fork (leaf 762606125262424593148619816980) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 31339772813353) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297)))))) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))))) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 68723570860077))) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244527))) (.fork (leaf 69823350956091) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (.fork (leaf 69823216607263) (leaf 70927023349823)))) (.fork (.fork (leaf 35738356260897) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 55531042021381)))))) (.fork (.fork (.fork (.fork (leaf 802244386511778662864833232900) (.fork (leaf 4391237) (leaf 807196751205625974773244248070))) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4342091) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953849358))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 62127843434513) (.fork (leaf 831958574084535202057401466896) (leaf 4227409))) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 51132995625029)))) (.fork (.fork (leaf 64327403610181) (.fork (leaf 117103961743429) (leaf 841863304062557166928214392852))) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863303177095435342177665044) (leaf 66528305946709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 65426780905495)) (.fork (leaf 69826975096919) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865689) (leaf 851768033450251791294591041608))) (.fork (leaf 4342105) (.fork (leaf 67626206978075) (leaf 50033349713947))))) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 68725718556701) (leaf 69825498701911))) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 4366867)))) (.fork (.fork (leaf 124802288083011) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 881482221023039860632889884708))) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 57731273482279)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 70926621089897) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 69826572574827) (leaf 62129856929839)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084186193)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939))) (.fork (leaf 67627683438643) (.fork (leaf 68727597867123) (leaf 66528306159701)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 69827243630683) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))) (.fork (leaf 70927023824991) (.fork (leaf 70927023824959) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4325759) (leaf 4358527))) (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808577))) (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 74225961426947))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4571525) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (leaf 970595771292620742025836265480) (.fork (leaf 4456841) (leaf 4473225)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4456847)))) (.fork (.fork (leaf 4505999) (.fork (leaf 4571535) (leaf 79724190736521))) (.fork (leaf 79724190703633) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))) (.fork (leaf 118209782145159) (.fork (leaf 1005271995260933923337441165334) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 122606352326811))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609)))) (.fork (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 141302345244833) (leaf 4538785))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4456871) (leaf 102816082665643))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4506027) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 105015105675311) (leaf 131404458745903))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766673))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 101717107974323) (.fork (leaf 4473267) (leaf 134702322573477))) (.fork (leaf 134702591025317) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 136905640845493) (.fork (leaf 4473269) (leaf 135802505322675))) (.fork (leaf 135801968418871) (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 1084509830362490931464203714710)))) (.fork (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (leaf 4473271) (.fork (leaf 106115288719541) (leaf 136901614297269)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015642808479)))) (.fork (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 106115691389089))) (.fork (leaf 106115691323553) (.fork (leaf 106115557171361) (leaf 106115288670369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 1119166712108040132263515553860)))))) (.fork (.fork (.fork (.fork (leaf 114912724066501) (.fork (leaf 4506053) (leaf 4587973))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462))) (.fork (leaf 114912858284231) (.fork (leaf 4587975) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 128107668906181))) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096))) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 123709622460617) (leaf 136904835801289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))) (.fork (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979))) (.fork (leaf 121509793849541) (.fork (leaf 130306960629957) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4587981) (.fork (leaf 122609439695047) (leaf 113813078204559)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414))) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 1153826010967304756176192946258) (.fork (leaf 119311441764563) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4587987))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (leaf 4473303) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 122610245001371))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890977997)))) (.fork (.fork (leaf 139103322218715) (.fork (leaf 139103053766861) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))) (.fork (leaf 4407775) (.fork (leaf 4489695) (leaf 4587999))))) (.fork (.fork (.fork (leaf 141302345490653) (.fork (leaf 123710025212065) (leaf 123710025179297))) (.fork (leaf 123709890961569) (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (.fork (leaf 129208120270947) (leaf 133606166782051))) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 127008828350631)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 130307900154029) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902751813742)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4489711) (leaf 4530727))) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716307)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 138005018599603))) (.fork (leaf 133605898215603) (.fork (leaf 139104933028083) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575382764907675556429942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 141303956300021)) (.fork (leaf 136905775554793) (.fork (leaf 141303956299961) (leaf 141303956185273)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (leaf 139105066770555) (.fork (leaf 138004481400955) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4588027))) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 1267728283084220674327277207680)))) (.fork (.fork (leaf 4489729) (.fork (leaf 1089541) (leaf 1105927))) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875))) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227)))) (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 117107719839761))) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 99517546799151)))) (.fork (.fork (leaf 100617058443311) (.fork (leaf 117109733105711) (leaf 99517815234611))) (.fork (leaf 100617461096501) (.fork (leaf 117110135758901) (leaf 138000991215671))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 11677319179)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 105562780467216)))))) (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (leaf 10201751576) (.fork (leaf 11678146606) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 12886106176) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 95667712540696))) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 11677319203) (leaf 12885426211))) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 105564793733166))) (.fork (leaf 11677491246) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 136351119769646))) (.fork (leaf 138550143057966) (.fork (leaf 105565330604086) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (leaf 117660629778496) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (leaf 14227767363) (.fork (leaf 16643981379) (leaf 16644595832)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (leaf 117661569302606) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))))) (.fork (.fork (.fork (.fork (leaf 2629643) (.fork (leaf 3022859) (leaf 3088395))) (.fork (leaf 3285131) (.fork (leaf 3514507) (leaf 3530891)))) (.fork (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940363))))) (.fork (.fork (.fork (leaf 3940491) (.fork (leaf 4137099) (leaf 4169739))) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 21543125008)))) (.fork (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 28925100048))) (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 30938365968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 2236563) (leaf 2302099)))) (.fork (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779))) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3137683) (.fork (leaf 3285139) (leaf 3530899))) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4137107))) (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 21543190552)))))) (.fork (.fork (.fork (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25703940120))) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 30133125144)))) (.fork (.fork (leaf 30938431512) (.fork (leaf 32280608792) (leaf 34159656984))) (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2302115))))) (.fork (.fork (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3088419) (.fork (leaf 3285155) (leaf 3514531))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387)))) (.fork (.fork (leaf 3940515) (.fork (leaf 4169891) (leaf 18322145326))) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 25704120366))) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33891401774))) (.fork (leaf 34159837230) (.fork (leaf 19932823606) (leaf 21543436342)))))) (.fork (.fork (.fork (.fork (leaf 25301532726) (leaf 26912145462)) (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 30938677302)))) (.fork (.fork (leaf 32280854582) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20738211904) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (leaf 25570050112) (.fork (leaf 25704267840) (leaf 26912227392)))) (.fork (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776))) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243))) (.fork (leaf 2547779) (.fork (leaf 2629699) (leaf 3022915))))) (.fork (.fork (.fork (leaf 3088451) (.fork (leaf 3121219) (leaf 3285187))) (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707))) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4137027)))))) (.fork (.fork (.fork (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322391116))) (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036)))) (.fork (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 22483140684))) (.fork (leaf 22885793868) (.fork (leaf 24764842060) (leaf 25301712972))))) (.fork (.fork (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 28925591628))) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 30670422092)))) (.fork (.fork (leaf 31073075276) (.fork (leaf 32281034828) (leaf 33891647564))) (.fork (leaf 34160083020) (.fork (leaf 19933020238) (leaf 21543632974)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 25704382542) (leaf 26912342094)))) (.fork (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 32281051214))) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 18859327572) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 25570213972)))) (.fork (.fork (leaf 26912391252) (.fork (leaf 28925657172) (leaf 30133616724))) (.fork (leaf 30938923092) (.fork (leaf 32281100372) (leaf 34160148564)))))) (.fork (.fork (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 24764923990))) (.fork (leaf 25704448086) (.fork (leaf 26912407638) (leaf 30670504022)))) (.fork (.fork (leaf 30938939478) (.fork (leaf 32281116758) (leaf 33891729494))) (.fork (leaf 34160164950) (.fork (leaf 17517445240) (leaf 18322751608))))) (.fork (.fork (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20201799800))) (.fork (leaf 20336017528) (.fork (leaf 20872888440) (leaf 21543977080)))) (.fork (.fork (leaf 22483501176) (.fork (leaf 22886154360) (leaf 23959896184))) (.fork (leaf 24765202552) (.fork (leaf 25302073464) (leaf 25704726648))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912686200) (leaf 28791734392)) (.fork (leaf 28925952120) (.fork (leaf 29328605304) (leaf 29462823032)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 30939218040))) (.fork (leaf 31073435768) (.fork (leaf 32281395320) (leaf 34160443512))))) (.fork (.fork (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 19933397116))) (.fork (leaf 20336050300) (.fork (leaf 20872921212) (leaf 21544009852)))) (.fork (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 24765235324))) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972)))))) (.fork (.fork (.fork (.fork (leaf 28791767164) (.fork (leaf 28925984892) (leaf 29328638076))) (.fork (leaf 29462855804) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33892040828))))) (.fork (.fork (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 8471527))) (.fork (leaf 8766475) (.fork (leaf 9061423) (leaf 47380054034)))) (.fork (.fork (leaf 76781609667) (.fork (leaf 47514288148) (leaf 9667705))) (.fork (leaf 79332057797) (.fork (leaf 9962653) (leaf 9979039))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10257601) (leaf 10273987)) (.fork (leaf 10552549) (.fork (leaf 10568935) (leaf 10847497)))) (.fork (.fork (leaf 10863883) (.fork (leaf 48185458718) (leaf 91413127887))) (.fork (leaf 91547361999) (.fork (leaf 11453779) (leaf 11470165))))) (.fork (.fork (.fork (leaf 48453926946) (.fork (leaf 96379790035) (leaf 96514024147))) (.fork (leaf 48588161060) (.fork (leaf 12076447) (leaf 98930238165)))) (.fork (.fork (leaf 99064472277) (.fork (leaf 48722395174) (leaf 12371395))) (.fork (leaf 12387781) (.fork (leaf 101614920407) (leaf 12666343)))))) (.fork (.fork (.fork (.fork (leaf 12682729) (leaf 12699115)) (.fork (leaf 48990863402) (.fork (leaf 106313114331) (leaf 12994063)))) (.fork (.fork (leaf 106447348443) (.fork (leaf 13272625) (leaf 13289011))) (.fork (leaf 13567573) (.fork (leaf 13583959) (leaf 49393565744))))) (.fork (.fork (.fork (leaf 13862521) (.fork (leaf 113695990497) (leaf 113830224609))) (.fork (leaf 14157469) (.fork (leaf 14173855) (leaf 14190241)))) (.fork (.fork (leaf 14452417) (.fork (leaf 14468803) (leaf 14485189))) (.fork (leaf 14747365) (.fork (leaf 14763751) (leaf 14780137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15042313) (leaf 15058699)) (.fork (leaf 15075085) (.fork (leaf 50064736314) (leaf 125777060587)))) (.fork (.fork (leaf 125911294699) (.fork (leaf 126045528811) (leaf 50198970428))) (.fork (leaf 15648595) (.fork (leaf 15664981) (leaf 15681367))))) (.fork (.fork (.fork (leaf 128461742829) (.fork (leaf 128595976941) (leaf 15943543))) (.fork (leaf 15959929) (.fork (leaf 15976315) (leaf 15992701)))) (.fork (.fork (leaf 16238491) (.fork (leaf 16254877) (leaf 16271263))) (.fork (leaf 16287649) (.fork (leaf 50601672770) (leaf 135576150771)))))) (.fork (.fork (.fork (.fork (leaf 135710384883) (.fork (leaf 135844618995) (leaf 135978853107))) (.fork (leaf 16844773) (.fork (leaf 16861159) (leaf 16877545)))) (.fork (.fork (leaf 16893931) (.fork (leaf 50870140998) (leaf 140542812919))) (.fork (leaf 17172493) (.fork (leaf 140677047031) (leaf 140811281143))))) (.fork (.fork (.fork (leaf 140945515255) (.fork (leaf 17451055) (leaf 17467441))) (.fork (leaf 17483827) (.fork (leaf 17500213) (leaf 17746003)))) (.fork (.fork (leaf 17762389) (.fork (leaf 17778775) (leaf 17795161))) (.fork (leaf 18040951) (.fork (leaf 18057337) (leaf 18073723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18090109) (leaf 18335899)) (.fork (leaf 18352285) (.fork (leaf 18368671) (leaf 18385057)))) (.fork (.fork (leaf 18630847) (.fork (leaf 18647233) (leaf 18663619))) (.fork (leaf 18680005) (.fork (leaf 51675545682) (leaf 18925795))))) (.fork (.fork (.fork (leaf 18942181) (.fork (leaf 18974953) (leaf 155442799363))) (.fork (leaf 19220743) (.fork (leaf 19237129) (leaf 19269901)))) (.fork (.fork (leaf 19515691) (.fork (leaf 19532077) (leaf 19564849))) (.fork (leaf 52078248024) (.fork (leaf 19810639) (leaf 19827025)))))) (.fork (.fork (.fork (.fork (leaf 162557207305) (.fork (leaf 19859797) (leaf 162825675529))) (.fork (leaf 52212482138) (.fork (leaf 164839187211) (leaf 164973421323)))) (.fork (.fork (leaf 165107655435) (.fork (leaf 165241889547) (leaf 165376123659))) (.fork (leaf 52346716252) (.fork (leaf 167389635341) (leaf 20449693))))) (.fork (.fork (.fork (leaf 167523869453) (.fork (leaf 20466079) (leaf 20482465))) (.fork (leaf 52480950366) (.fork (leaf 20744641) (leaf 169940083471)))) (.fork (.fork (leaf 20761027) (.fork (leaf 170074317583) (leaf 20777413))) (.fork (leaf 21039589) (.fork (leaf 21055975) (leaf 21072361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21334537) (leaf 21350923)) (.fork (leaf 21367309) (.fork (leaf 52883652708) (leaf 21629485)))) (.fork (.fork (leaf 21645871) (.fork (leaf 177322959637) (leaf 21662257))) (.fork (leaf 177457193749) (.fork (leaf 21924433) (leaf 21940819))))) (.fork (.fork (.fork (leaf 21957205) (.fork (leaf 53152120936) (leaf 22219381))) (.fork (leaf 22252153) (.fork (leaf 182289621785) (leaf 182423855897)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 184571601691) (leaf 184840069915))) (.fork (leaf 184974304027) (.fork (leaf 53420589164) (leaf 187122049821)))))) (.fork (.fork (.fork (.fork (leaf 22858435) (.fork (leaf 22874821) (leaf 187390518045))) (.fork (leaf 53554823278) (.fork (leaf 189672497951) (leaf 23169769)))) (.fork (.fork (leaf 189806732063) (.fork (leaf 23448331) (leaf 23464717))) (.fork (leaf 53823291506) (.fork (leaf 194639160099) (leaf 194773394211))))) (.fork (.fork (.fork (leaf 24054613) (.fork (leaf 24070999) (leaf 54091759734))) (.fork (leaf 24365947) (.fork (leaf 199605822247) (leaf 54225993848)))) (.fork (.fork (leaf 202156270377) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348549,304679413665081591523086342,29856974738307892275596510602104840,244597423605448176702958263867608043544,25828090138671026999321,244597423605448176703030374238472605722,36348583872420101510567642270797856,249914984625695158228834904699001540642,128285431239459014621594155162642550819,337644439144631823594504201035474407462,200727545178449032575217684647669960745,3644649027684030516660369002538,186104251986542214890497141950568992811,186104251976636276724160523932803534892,305741587804228498985678562294759821357,186104251986539797038821883895200616494,798621995055,2079974655290402058660429349254401590497331,2228539930171862519384753442873,2795589178279578608743152335584827031729545696354209435709,38944762041267400733681391961641024,42512821916204311943080085215842369,180786690887057399296261342489443831875,24907690380234662015093871099580486,180786690887057399296261375476134842440,4536095224758256227553485590601,32886730854116157514563312765433374896712696565837,334986226631124635566015799560618381390,249914984625695158228618696732784169039,311059879278437808195661973974506147921,33207904784008811515986,265862476152207873676006382408867254355,1644360053834124851059899494347431228936276,38944762046103104174287087970193495,43567269502090665129625028923592793,186104251986542214742670987781759832155,11196329902897373607183213770647568946155884643,16876876378826627694029421226233994,196739373710084838569004015051107209355,4753999269073820604872522731660,3169205089899514502266808701069,139864739982,334986226631124635566015735788138664079,140940972176,145237708945,143085244562,110339657876,3644650234838908657026756776085,337644439194149424428049649083057311896,3644650234838908665822849798297,252573765135816230549585931148931764378,337644682622678749505226878858565652636,147387617437,42269670743487100654289191162679455,310727143257405572244050080,29856974738307892383682901658996897,233350872963422064103657634,149531234467,1393942805241865055381543468358171901038761,146314006698,136650199212,20122051957483014270628282619662510,212692057483959033993285391561339703471,170159033773666788687159109982517727409,272040336582231908244263090,129667797172,146312695989,334985983202574757716887362800646361270,3644632100508856551023087980727,47375869029320258097336,35537218121318102752085457021636814,212692057929625910616795628322530791632,6154882267793533346930356730734165266135311712500276596947,2206991148294064896001969964121238533673771585601999573204,162180745131974368052331511499049046233,311059879040742439877716464795069845723,2228559274755719629756098711778,1355806588860811207703833258919812666921191,165503571653271489554828833755577618670,25962752021863400093072131648688373,25962752021863400093065534578921747,162180501663809199872569316104876757274,45200453920992354535787272579114558733118032592747556469248314,408123902034601810208539628483673678755738711094399652629399736639,1644360053834124851057981014944967000494400,36600988642528737661249,742363917589714256436199464882610402486648451896578374,35537218124943994551041024373494089,1328590645647115055206127809316586777645391,297767842154864438560189097180766671184,24016036828635119678110564402598226,265862232723678548598829126245079847252,168167544569223673920590210194451599706,15118059905567551849658019186755985976872846083715217959376986799838792940814351241613,196739374353883778023159022993400926660,37340263730876367901156,1611688954707015909566456712245478370316773,17971569796376534703498513132354462108619987818141048744273473908058819881637531390463]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19495891102804341560095506607628431154820845659321225354323399158264061391004382490836727226188996109452891967352913234613637877801111495738866523734185926281270413271227824114376781320364185215516404508582610654722511869043076735975721774837238366841255974710840019587201420014869103845466050076877014472355970019218141383278889381460960912063588041578426308912467877792041433155211114048083044807661796920911368487088022711556076015533349280600751652638499701449104475437744917586853636560938190752370063768461252517516991850774260058742639098831526434072249625215650538749223828148871889793060559882306800405341036608039004879561570242880940968174984842229114398836842887514638385848748533321764187021627723468934664662125310018068476108127772522197390887260942580503827107569148137874478368514399539863531869394163385386964831581532022440383293043025614902462825002299249143464441739555775239616322643074065911303395103971271044491449450243325988406864457381425729963285620383306971231959612533439057538873951210148922610487620793327335974919958690015527651146155418314176219986707416871841577016596582636028508941892438699144438263962484349461326389653773237743934008272653618783759940502849849939103667804564884033075296346301487869163290634402746579697583404424385271310059427102556891285034177732617519783654414971944919837808468366963900037888210801408335050559447738053376704914437855477237820001647814355644751261282716111578026161946677889074341200317836755992166810165092209298885410631445865342079063483495589014397026038471668543473893957507397359501921732579316225834330182328297019978759713647584408004871169754770215289681449778459318755122517790100108915617445150616439367496673602508887566160164841096107564810516396036840645398471253497958023528995147929360725986024727432799710496367796389968661054102589488548952446261756881471488981783382596359768617389564956509587154715396418205967079080281683808133227918143958256517338156265225519828930674058960450261722003998672325251335316369916523446387728269671563567295425362717770819895032393185050196453460894179603771618843022825010823099565596007183377967847109294979158699472831687730839160949020169176511868935623189952633814676326292647777944506246454752949679328328856898778722824742515106614025771683367180222390821152274280906934594731094012481929985322793127651774781790652373682904798858178766088734479018960178184307091670847625904105502450382518587203728643321943985058000147036978484213174479788377967142583863326961565234515712558331788993420411860386202628501600249201126133943903921367140787707802490410886937143876129381587320405941647877136086008844069921911226659199183488499393865394022015401335427568195061972145922863252806905635260143611282525387330628415121654975609196848013994781015290519168342313953751143181425903121344571722861238157045180101018725024829628679926911384253718825033135601957165836232467061670878501931225896612501898713762730651816674395929525186817323146583148200630545927354591736269583721836469858304217799499344579320319522281679154343832708418195223211789393505771625766163538226908233568160843169625528881467816885159440485356569176467078085297342759052421305733324868371164967063492404162651428048358570389803006)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [28052080996942482791699383212808056014955657866774809323739880273248293378,1355807253474809100161769710823342807093770,209004190203027195483829063202642501465242642108880671530757198374,265862476172014914599720371987679810150,1882543288540797493489690645251534008861541035696525885591503948680071612658356941,43162096766047774152942870219264765,2436499344496882689379034403603,751328401830199965595201289394025873053751355124290338,28272586392505585382225050986093619222957137483756185076726719907483652942,43242750948432238402841872903017387,1882543288540797493489690645251534008861541035696525885591502620658622294035043327]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11621796725359753084182486022480858173827357385779910633323213893648273860862742956615078068863193948004942469915812905183427585365429142472840352730722361711434793898364094752279437194636787353851681189178132187667026514909698417052279556405330771044188973623152623966965420195928006571310023734887585922917308629737629355461869101506930434743939272699340464309124629249028509462776423905809583167962155276469666539821446595393757787456898199046692503399828677651979869691407816009752155437947279546263011953152958393196374256172412910955864074409651918071680386334484970423215937016325043245292075715858380870239678850529955124287373831367166677549545821283334776107018206567348655535958067175660515927540000579891549859369774406718101964458649637045934847062109442977845273299730023718735133314318531023334266977697235502840953865406886181425579200775334582768190698024697389606877281824038346449823154221164227119483176898442421161984389402727928952080323336358756364944379060431368538124282233856627997546539054656897800248780447082261304854466840231702201306442323009886787837659580742529185489070501805649170925409010980138196804034472027550835479334355283024392450374755709150360992273164718651724162129832214754992933792267543953297649429355417690852559462319080863216998578210126189551167037096589405204727369334849023900259995294788739074040473289592769018350500168970847168127252109162807281492482544417084187348812922862132759186123105196586487483455772653017829894715470814241091669818683332599545891504170008115096223262176372175723436490602980840089814799260534465317310300268544721315466512149001218965796107052189270376249629093313863353059273844049164180113612636856259337827146198786812508738103531123052357559738282637706012250205085190169037202901691525614165068774189092875258345205895147163962025853715928936580168358899495410465628028982189870111378474499850496206954984394700665860753855728876258666248776018917151977365967103184168728273771291967938746962843518813881847360280825951709097808072368146922476013092634477282888281683646174484289427874513191503134529831601865899971443257327193488908342954316962947851930634486798800492931922933981049263995917348593927166354679670205298159096834814545768601317579233248267298577558163405302254475135218570830191791136467109905843605302816257668445668560234229779132811240876623103977663922886455009835060741254270727605499199176551923984863203072058275803676726464487305573088393047869115619602650175383176373274372379415285919684801858674524493301954119070248809700608507497321272996578339722689028243838555049624362818870287060036372301202128746379536657614806265062755790523885033732485104840315131592781267651650604826777180180096580674421410381206010294870380624659999091569077587223327946443780125985363947884417216778120994441786396875032294332776)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [29858083935000943687662457752917264,30830530399284353119650688324736273,3208861485626584720714412201234,201928655776993104363984713057525049456106242798787585884271005994126851255490201799824659,77965551059639780623281909374671408680671900187001376221758055688931185940,1768273562799984723524768664185330592289910193960746471244163475665103628168478807771617465621,203917948722632251374318016473838262492197562746395790823107648145205404768522726974723350,191982191048797370085219468148816337640359187289358746691959530445888817914876139593307416,1898643865285391833047826840736834817931592049664083932807592765455919834839434702622467331353,1898643865285391833047826813776888150780952254997068845787962091818775412298862221518857082138,1898643865285265844921915021824343272240328735515518797689986717508663231800094585050736399643,3723878398533908730527130326302,265862476172014914599720371986606069025,297767842154862020708585894520412968230,38182514112874553384027644815468962540860745024607059241440448297208385909816459724338163157470473629138362340649,1644360053834124907879560590187592115754283,265862395022569459364472591800288679212,2911758290802637286683556648237,10544766670267242479508822560052658959946198951089966421296,38944762041267400895810977473238322,148459853107,69453588502791748937939233148729502478993892049372248598902818901958692673338172038408395559196202293,305741587853746100557093773290724791606,38944762046103104066176506045404472,149533594937,337644439194159096572332202881644893498,311059879228909325849004238567654430011,244597424051106590845695162835050861885,34887794776707811614253449079100735,244597423595537402833829644264231376192,244597423605431251003163465779297948994,25962752089563983807211123655054660,7405832655303098032860190200639126858159774909499028280646,41657524977320113908159717963498964063937754142026,3961659608259324773984574608717,42594189297145527381072347183256911,35374632025900666463176820036080977,212692057483966287548203083734434747731,1436882652777240755006518861403308739207581226020246870,24528077307638370466164314631827803536621927758521704986941263676798775190003513595223,4575714140242945341170752361816,18256317950211226073081385088456026,212692057454238801643915383324452230492,277024464474870885893789832581922701297537189075705206374278870494619091904019346809460061,568963797582306763291770887605383434185724803283800267315398077919357148503758732988406269863880954254688,44542568424457712653901311507502434,200727545010123037155373195676716569955,19310735824332138836455026089268581,212692057454248473050364196373801211239,41945152189828673927506035142104424,19179936792280510984634324066264286912658019690,38133366589275718217158620500137324,1393922866253971295139631670068170143307120,2177924134394756379912643275982019737687409,10544766670265815057580245487241964792448763014180277589362,38182550829012299155496851495544640401594913894107048578481167125166143779863013933715740162118444343770834310515,209166600646522344594740596,2693952182760441666778899551607,67602167699172986289648563642387677454441407845755,3268289863133308068728265839996,11419179463199814525255429935495506578992010623,273045878583592592756546774596748134576733539869326424634755158679473815927919079805195651,904031575804392245143645056591249485087655456158094730,220046932698750865074034059,244597423595537402833757533893366814092,1481023850745307100354381416260042962179469,1101580559825538042718301262144090851154053824177018256,904041075565377960457624274094220849208906528489477522,196739374353872897248060642359234532756,267575322983084941570206944236631330025055950048456298655487037187529820386126999042954645,1481004570367263352856031381048371540399510,30506011848043777960030392468936090,38944454997077333451023074685097371,380176407275923842260080016913644009504578146004178332,568963797014821118436166133228520705790047873612625955346562484300913753155986781185720127796122279679392,271056585637953448065294619973659075905759143104037732677570285025781936865214732671686050,134470283181828374355261384539073572209962262992291,32453915510862602248077773164025253,25962752096817538833002882751960488,277585171890,2515960458220979,326455039412,355448427957,355985364406,3074590211806647,3078988795188664,26556300031150364089,3241736380454330,26592333226215839163,415049553340,415586489789,3641997804803518,445116814783,3646396388185536,3804755053811137,3809153637193154,473575626179,484314355140,492905338309,493442274758,4200627558520263,4205026141902280,34483602951998117321,4292997809608138,532101699019,532638635468,533175571917,4521724145669582,4526122729051599,4530521312433616,4684471730935249,572371932626,4688870314317267,4693268897699284,591164708309,591701644758,592238581207,592775517656,610494420441,611031356890,611568293339,612105229788,629824132573,630361069022,631434941919,5172714486732256,649690781153,5326664905299426,650764654051,5335462072063460,5401440822859237,44969262724642346470,5489412490499559,5493811073881576,5498209657263593,699087754730,5726926329583083,699624691180,5731324912965101,700161627630,718955582959,5889683578590704,719492519409,5894082161972722,728083502579,6056829747303924,49617544891847185909,49653578086912660982,50230109208497198583,6219577332569592,759225816569,6219577332504058,6382324917835259,798422177276,42350324925871564904188193846433277,42674843479529991630971349867009534,41701287818554711450621881805280767]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9211688110270561625004674068379785621907377182268177671998719011573311343068945677660120991424839287898926248080678958255323906629020132171455860118633304995397497028286886323088212716329348684127995803486530178168889710720527419359692303937475514446916823335853276381671665515306685354600269104751768905509379131320079770690802024015185603756234711810688209247102846469097872431128305023146660820838817500677576921471526344001565465526974952251949007763747415297549869939688737076556505529798737922364340633567765199661183852149784889105375219991176861239148690456360560810208648359189878685184569779723029940701953299799389108695208175994673481204170807737492488407519014077498862077741190750684530742333998261934619488171654161817614223694420606444138757117386763040756241874941541384562880697401784138957784509098006264694508463501017228629071863151589615550570918933475084867290027605889715939859540969102709285446839542188645542839492811524118582693652547727374946980462481218530015147900704010560947618824984383672111779787316720275877180374815053459625590446696553954401713155505553650628360686414915119923425055103732553434542736894204827477276524184541764162554353519328822143279408383217296816338994358127169000288114617423979860942773937212226653440108384273852527121010269365090655761601657452101891844492994913876052905844605201683406300569150959827287314703450198002645527058565584685710983627566385788775247583153143350600220804947540352173496844793727259948480034876653077531475012671941787156408876877230034822221312118168064449715954044415843486811062392526056825930917766244552407845206159495316471742790369586115867553705010073163397226653480978990237027194489537429137703680613708302781892221931243288440729401557139299474336014451329093235072167965984706552919690227870642315731882427774289661350452364832043601457183787317930952485404126322870046798275975934149059712053679924879037364253121770827690605444168242637903833960886394553328493989647363436202424109018795955258115691041000704600099897992036021685644539709265639278419252879514239227616057042207938857110320171462827221118722474375819047206761539096178518750063076770057224078704752027571097953191346671899406704759450261259656478025526317949564291027555337312591813027465893179389547520719573766226454410491278899618139745997680790888589809751710940067185625492750741381320736473894655362426851605534927846677949485156632007883577722704280081207333602043689529022908274412557198627714641622187170278105014043595172623880461551753951554748339351058460160339459503391182858132895764658528348370421364758789733529673020811339544883751742858333116719576223438815196774377047848756550428703642767556606835295425906935573689250413762265975939818093536689342358083722752234908491074215916375613479767858632609606893620647221619822216632032418267743571659629319405224753311845276377245104422751331974259734216253658928239965060183135783209645520965757517800593799136621143085505705805244490531619036096125869337593261268607179644263590127142324587132780343188752718673962003235452899544251781792104241202854571977597249452906087896942897674402101021388896697039200008121979907001809797961023775514932608775999753476349230493300597258687082668179750227518917889694588203586315539978221806241032964334502714703693351040642721150671133925973629464525622392093781999127348275858377031374555035639810650867143871352051537094128232117295348343188160562299559642894545867446655171610133469034157967894031662661061157500803059595191748511575380865892222613)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [42837340469862738669863241236420098,43486615319706200879726026239841797,272548555347182807991760766718099538426060511556429775829891676956461415356252332798285322,274537848292821954560382295710686821786462336159619166699653532864034053344302466300417547,45110475893359959425771834543511056,45434994447018386152554990564087313,6542160761198098,53581279764539971091,52248051546043520532,52284005576271795733,50950777357238408726,50914823327547069976,50950777357775345177,37834773508040889882,38375192269185816091,38411225464251291164,38447258659316766237,42374876924675167774,49617549139278894625,3370885557470874579863148066,3329777062053555943322687011,3332195208840690381024925220,138791065125,138790016551,138790278696,138790802985,138792113706,138793686571,41944676733798531495709248820713004,41944914447302065171209562179835437,139867362862,42269195287456958222492404841289264,145239021105,145237972530,145238234675,145238627892,145238758965,145238890038,145239283255,145239807544,145240069689,269067292692314299619303716611573567855929890662947642895231446864328539951818812800931386,269067292692314301496673090981071792545357318500848341807808429118209298877164599169553979,146312435260,271056585637953446187925245604160851216331715266137033764993302771901177939868946303063613,2273827090667070,21295536959564420671,43636038753577604672,43708105143708554817,44248603070227617346,44969266971537118787,45005300166602593860,45041333361668068933,44933312941845780039,3017836126260981110517077576,46914980341309445705,46951013536374920778,48248287725180032587,48284320920245507660,140938352206,42593713841115384949275560861865551,142012094032,142014453329,42918232394773811676058716882441810,42918707850803954107855503203833427,143085311572,143087146581,143085049430,143084983896,143085573721,143086818906,143086949979,143087408732,43242988661935772078342186262140509,144159774302,144159905375,144158791264,144159577697,144160364130,147385390691,147386504804,147386439269,147386046054,147383948903,147384342120,147385325161,147385456234,147386373739,147387094636,148457952877,148459787886,148458935919,148459656816,148459984497,148459918962,148457887347,275035171529231739325168303589335417937135364472515815504517014587046453915969213307328116,44867086978116139380684467528078965,44867007691916920606535985130706550,149534316151,149532219000,277024464474870887771159206951420925986964616913605905286855852748499850829365133178082937,150607009402,150605436539,150605371005,279013757420510032462411361574509984657939013678894597244040726402191729892069480311592574,279013757420510034339780735944008209347366441516795296156617708656072488817415266680215167,1035006093902342641906566016979381874109262862486979047393700290653926606837376,27277047345265710723,36501545289544439428,37041964050689365637,37077997245754840710,37114030440820315783,42269848960903835281478738002482824,42594367514562262008261894023059081,43243404621879115461828206064211594,164834981778104946304777385899448243851,41945350216704183943947613135672972,42837994143311386508185462827783821,42838013952770161861408697499457166,42513000181990477314493308056508047,42269611266746657269405941041075856,164834008103592057617981470024741033617,43163225779453746131677400647472786,43487744333112172858460556668049043,164842770223450787612399675505003075220,45515668438861625791706024665814677,19148456740462739700920832449975958,19148456740462739700920826275927703,164843419934070030979772996301038032536,167501875925639862725580610421598852761,45435014256477161523720047385777818,25187042864483210907,25223076059548685980,26556304278045136541,1782163117026353967805830814,1784581263813488405508069023,29835245866313914016,29871279061379389089,31168553250184500898,31204586445249975971,33835088852551538340,34411540808761939621,34447574003827414694,35168237905673852584,2314155410628328609527174825,25963197756440607443559670334101162,24649494113402478560056727668154913263684844091648875230013550536392437897398706280107,1768273562799984725336670531321745945052978415584599502556506215835229078590558856693725566636,26286993318058866233089087030531757,37159692081219635016118158491752110,1898643865285391834857851284585572771386519414856726581041294492344761565247224367432049399471,1898643865285391834857851284582281762271877002772416642676179791334796093515957207705352181424,1898643865285280672642159017190875703187499739629523742393621394513512472743461696056969172657,29857420399139886651724736125900466,3169281252668908119266956416691,3169281252668872081673844430516,2852329916837526664636671989429,4437086614293784211702045218486,4437010451524426632295009490615,4437086614293820249297304688312,3723878398533908730527935633081,3723878398533872701730916669114,3723878398533908756916214699707,5070913132336882697309108836028,3723869935610413541557664487101,3763492480381300689683561191102,3723878398533908756920510715583,3644650234838872628229737813696,4417277155518394959670354581185,2674044787859293618926168250050,3327698894432680633322242053827,4753961791930654664802058639044,4753999269073784576075503769285,29856974740725743914825768683083462,3941811461496542637806823085767,3307908780684068547398021355208,3307908778618033211142551574217,3307908780684086572792720856778,2753282622960706511864854681291,2733473164185317259833700914892,4991683760158784831759117457101,4991683760158820860556136421070,3723878398533908756920509667023,216680227991626146631373964474400741072,4971874301531059630702225725137,41216362200272439403626001102968530,5031297842006212819711761979091,3882383085170482968103345067732,4991675297235325671585865275093,4991683760158820886948710454998,4991683760158820886944415487703,4991683760158820886948711503576,4575694797429831507103957063385,4575714142308998702820923479770,4753999269073820613670764811995,4753999269073820613670763239132,4575714142308998702820921644765,4575714142308998702819847902942,4575714142308980677426222143199,4753999269073820613668615755488,4120096588261364548656664418017,4892646137836059539611007260386,4734189810298395324043813132003,4833217762395335503453114078948,3406956073380423191238185064165,4437086614293820240499064182502,4437086614293820249297305212647,4437086614293820249295157204712,3169281252668908119269104424681,3644650234838908665829293299434,3644650234838908665829292250859,4496476307207549781085215987436,4476666848432160529054062221037,280485769175771769356346497237945358062,41216362206317068411627154429089519,3644649025913053013600563107568,196739374353883778023104979797872482033,36348613544294680262278551577204466,25962722379003041012127721604519667,25962722369331634563314672255538932,29856964829951874714095794441852661,37321971173552990736608852999280374,41216391921713714539212265485670135,30506011848043778176238358955202296,40891843652658051479112226904381177,40891873368057206489992163032307450,40891873368057206489992155247580923,25962752096817538851015082238056188,29856964829951874786206165306414845,244597423605431251003163463579737822974,69453588572058931065890000928391532493374609775815610875955566688670113380957770273221863820815013631,69453588502785781059102311185122156468511703321853754314765906479988093778195257052832843929280255744,16414829489969283978913743081716961672618579713,175400714450346771851381695739424308123924785665795,69453588539461878806746643908355134073013126427582666821210230098946839980889226860158739405587388165,30506011848043777960030392737830662,30506011848043777960030395153749767,4549711394572603867728902718383357571207632649,30506011848044368562144912617510667,134472424053356800607080223148494025751093180372759,137395427083014637159556937129512508259375869597464,35374939035030261663501614721931034,3308016377443467717803225061147,354244615838900883189965544579389298461,2709764283604882841754565347264105536880206612334539552470250528708444,2896650335649181557428597256690425469671293,38944454997077481061004461380474783,303082807254490927556011996220332709841,51628402257455719594682325192380437625706112766104604936771566,1101598097845098910573363447309292272316353512673286129,1611692281590177674422203279296878770132981,1030385394469084045208962829501311825367728130819410571947844864976541359595611682640824732186082084952063]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2420434116304836220244598317070886301354579383736139092476143901464176286269118445977285163673038858279308000315155779223582228961562833800195632820911598566927196153010955809160405675412386891189451176102210868786364953826776727500542661210574302251937164005285359614443390933978645039346409959360029291932798563542020183439553917665737713735417355927140747082894852409615955281255247254808035237589289167461941000712045754252438017561164221587259132880063508691865533103449994395222231344501166401288554170131966794581605303184358191925234110563243633761684469553409408269652149972173519325367762189655708600934283735950983786608437446258924369822455899770317353413838083656009585800137147341746533573800391601644140141811268807834674269562690336448441606826484459227133223333210411335481846156411240136602694545022835972140762019602696700990078172556297195128904355502304413873059985736595745790026476559991181180732841629470719848269234994392076615345161162053532796954124856838322647607321128641029465413668780331777418259791781711823067613207592201663733418687166717110267368210167254681617684375632147310641166967367824172585335511294554051510624405334935815946555186132910461192150740132953552263203629194300547477606098741770445661994533451181240548561344716285939030836530623086261545746378823893717150405408041613559826437075587280758908263555268372346000204529536177749956021962332356171676475909478324569292714254090680163505987760811779081527683430455250338260980742879366871146952884559715648086331471122516255298305420117456447244890719906818460896718008913646292287088482821905611938948763290633323861717579625845473699290589052291989078907247767290533207620524156552035608901486534174840735182746036081428880627593875676320229154649334634487792181028897779274070602820998831227707918046400130549039809235811550795731524652570781144038987843901089564720202358110656249000321375332861741325719432356431847429943917361270512209363368055136089584757634670428533666328758306337159518058929378386541565432759391587632461922702814887966986047781755697945981081206394084800839197275549129402456111610329191025688367351730778155914992988059828200900888323946865566419149253546148197476292624241863124542495665301484772877262437312152236841965143102082831178420229188270782555747221032316776465178968959753908937133966825678390126719067199071969936486533222487929100436048737874059760606571849596440216102578605154335483995785467950909016810873906389888191678304967405724020432776489122170563502169446144896781563414362123208301684488403541558631214871323660013555143817299670297466601557903514266085449986511231602801157598585872083551663160342672262221200717377830335833749304196299314366464854442319880255564050615017839375275785794234482912447558811808070066532957748357363286865088684910770659959542107651977250253987702411635716748856838548250011012203100785228901041425008746001491506772759764309281561906197672647636039099295508738643838339296875606535111077809827628562292212449176367289721601120892585455590853356101915414694961500252290364424546051287271660260548895221949180765754074952814544381239009660003711700076793670690232575496721381382332254574707057095413750531880680872726509892612852014581003381793972992575995538343440780739326641530597268420464847122544725586915609098883987318663263028584982012100837686704448062477731958178575875470641989181760440129942079475949059017787238074521489785430152241738971091949847491004855577478466869953539298312927784551030689011637831910177563135289766195350255040822616260536428356657881751388795081047851792215774785765201008717053556483545136528168299270779656690719155565145746232751667697352360824212710560912767292282768584136365381002751619858203168526732818578266191432268737032805631425427581558676652007546984990910644641555927592361664068920601051095517594915638753399240107745735381132427140739399088933237393661390253092975997078404548836458498)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [265862394982955378107340423002442962965,1101589328612267463864897248809887679241786998291306520,30506011845625926320801142173079577,353584789282056866021444330250694629403,34238985495089327314007140776122399,1481023850745019859579198114395175669471267,886073374391403111043590286459438851384822646024968229,22068687928581750510445708561356838,47488005385650867809738783000436189590894863530493219662232857285398632492,203386082170886125924148074849304647725,36347989610424589072672802137446446,343615741612568160409747186292697929776,29856974740727514964384231824332851,183031464751641103536660631728175420662917198118227765445862597987239765235174267989104702,59303795131343256102683243438141650581883735514267013359347858575783467092,2232717765404121563068504295330941406496467713708478649254592497788628994750705773991312005207,265862395022569459069324686621476657241,265862395022569459364706811967606888538,1101580559825538052023627637069929890192535368644171868,51629039847445582667769260643530041898919213469986312661243999,303082807244587407241764982834264807521,305740289611161948329642283204863236195,4660951427606872772764788779856438638559239257196631944691541069456397277067431604810021237499716021991544938,303081428020921273522829946884962130027,36997413005813602061590891610773613,30830530399283615249872336041449583,345595066740414468456295779262844568961350184391630246117627966708198163159153,265863855375867962913309200399693518962,305740289611161949215212099532488087668,789934597633484797217825727015686499771841836015422750569937672313,904041075565377960457624274143789021458432763715917946,291116347560376119566488224248735930491,4575714142308998702819843741820,3308021226281116220163967359101,244591987919657472651178308204752181374,38944762012251852933385782236813439,253903155390880393487528392234463107200,212690516020836410021178806148493482118,212690516020761455292052988652118087815,353584951541336113086410922290035366025,38944762012252443301271329315494026,43484089617517743236688503461718167302166164904075,272548555362027716455259160425055181556195110067957880007253082276165795109219533812177036,3961659608259324773984574412965,273045878583592592756546774596748134576733539869364538918711943549286493100044503431288998,36348613544293942338457013966608552,13470597561009150779875443102776468853170018473,279013757420510032462411361574509984657939013678932711527997511272004407064194903937685675,312388539039925561306543380753816426668,253903155390880393487528392235268413613,38944762046103104012139907586726062,37240900967143111301280301044537522,25962752094399687139712835882326195,40891873363221060489695665292318900,69453588515017446726467570383694102442427114303781673913628204374699410986872056010145980900850309302,38944762046106646003185838929746103,829430722539922471021843702687614047145053515356690814925503666363,2693952183647488731954828155068,4991683760158820860556134226109,36997412994932088985341109347817663,41216391921715633288841700593539265,305742967057593103798700479629672978628,37159860451945310204367207345002694,274537848292821954891720064933541077133071114269180516148868048889486955629905006610913480,69453588523165590753237141880519184484642511251736503393240460190518330341834359758399059206664919242,46408252841299297150888702960072397245341115947213,38944732330706457938591391767599310,303084186616800300898129499820508059855,372204042546194121397460360335843203281,32453905642403350847595833979312338,372203474559489802933572223882201471188,196739373710076376088194644050213837013,265862476172013705378482625205320030422,305742966938750860027394045231904463064,180786690887019922300633359198328101082,29856974740725743986881163159967965,5031294214637899650934769096927,7405832655303098032860191661279645585153106096633852205282,40891873368057206490011954241607907,269408099156990343750078204944663368059641247310125284,3666789717468756055520180534594975302442822852179804280407148453796072,4575714142308980684023291910378,353595011675925481313622101479824365803,4991683760158820886940388956397,34887794776707664004217072038156526,265862395022569459364706778965074811127,305741587804222453913786439643521489144,341258444614200906683808091031364788934652587824748794,24016036887872780005138174390311164,168821191800840131848027118312841203506587338119423,24528077307638370466164314631827803538448804805185333634695869717694128964573429274884,1366723538390192718138263144415976313592069,196739374185465903798283954435140098310,16414829489969283978913743081716961676645406987,16414992826172372786782687032019830715854657807,36348613616830967308897256181635345,36348613616830967416983647238527251,30506011845625926573037906215737621,38944762046103104048166506657519895,36348613544294680244259755021211988,1882543288540797493489690645242551984281841265696647211472509820663728464059275730,41216391921714895419063365491628499,11196199226492458746991070121044842151297161684,15361086216844159194974157625329776778527215117485870024089288178811056623778091768290,15421809464636554109680211467513883310855347688561223480082375719295594608912492501497,1955741550246583011337663818256422354555567419023466709787665646995306233355148517899571567103]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 22040200729247108593281039219140473656584375094219031950872637252341869598403933980097011172898961882438420659948641653393011579379309741828821618784565733933802235722467134521391105263966104839866543353667556021314421444467548630872570759928646491213677251510622237380051288981434363889132294895841277444073779789664251603441177751331544510998603105679969559238510796694797189823942684139234746433861223707107868762912722091383999652921294958302416303266440041657086973879443752433838040801509883294995980625616520492538317574816810455627752006995882780468967304391156583192125672611926828375704794000032096183860641608565403611615004916541062395621334752063875498897747280558362256642308820630541176873939571280585279748970922050722249578674313781113756446083492416510171486968207254961834832016346380000107444266796745386217811667695670549310607761956225588415839553794568144928862818898231355612120690276598813096556857097702052531245378571200945278696550653046724417340419422215048450820952714317133212144619707266819972929362731652857792570559048956881106702880661460166347789959129310983372716847705277334080587339472109264496356727305061401543470755110919399086438381270589340222870759458887958422941753069906882632374734852629697499515902429983107891180071213007304262700617107789079853916719336158980359213975095677640588723611995593700046453303731214407057335809207737651210972850303993042769661785355317694734578166337301152335661882787247619217194664044858485606058200502911185277460914704910989842434831667379476764922247765733769079784000896556105222624694965090413823207513562727930089901839344974237776487078185069153517338364330801468632416390573080907540840718595076094759609601713855027757135437557485636300752359134094062165806873467421130486078317501594519300893887292933019356589049613067214920904417213022752702565378800909081428773235254378917671066025504782546219561905880070074025460456878113636149314363742937418316513522310991280121479071016821352741622968724517489263368004312586780888516624255817710541497703397500122378084056237371500803962248464048205373734203241878514000981080265384846329229943063450802791252336768538235032050441569595899441028445974394894133650843220960478998341443854438212575394439030991633857199099453653754205153175253666207220001414451090380640462629514950480843082614080576680999054356776482993986094166181946923169072799347592931975502777938015355096011143842088155084719805430585987396745640246633578194337392279992487536528625667604743171935486773430256193535630420561294156570212616064567176176175972561719425383496390427433320827440549544579798764836256170613807742561422964295654019068683934249403082317320104850674613787026339928834871434756549505122760314928730264881734168332532827632765718921296001970853788340224876804245962741851243633831910388954948788080257425862130037889596376948211249652017546496520740004069110055090942242534162053530091899333676609100876817074097797310778728714091098727426616205888379447529121834970233478018887374322406232019043444338853698080984636018509099580167738504362699897014817870672646424516184439904201802347164823096783668009135093641173762241079641592792449107342020129117863945014200264573011568001673136494477397)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37322139518890043049210806425491991,36997412993724048717548217946085913,41216391921714895220887385137388059,212690516020836418285482280756957944348,134470283546630348015702813886870229444198434118176,36348613544294532688325962169227810,28052080996942482791687408763804218282491160341496688491134198597363538468,40891873363221060201438896029604390,3308045405389407639757883120167,24016036887874255834744861137050152,36348613611995263976402144514284074,40891873363220765053538114991790635,14485697026457474869958004992587742781873999186457177288332663574359164940286634076031349314329134,42374560265326369328,253903155380974455616898176337311636017,38944762012252443247225932884711986,88431287059663199562113333663126607758584455469619,319035490404372015524014714357975718452,5476929649892202222477537253941,156864157617870762744337563727712852534,44867176101329992963947236874852919,19148842992262549350840910433327673,99062618682,446096283949101959950211645,2989205819798077798507227785252851453860414,13630809339457348391521168549583425,273045878583592592756546774596748134585715563690833518344297734651830977014930110917417538,138253991962742876746046859520825104964,69453588539462873878267214694649979681735978011776455538038141879461511953924932170612163967802710597,19148843016445345784024781799430728,86177520201,13202955910313004274641874648840216295363582539,2814900155290158316873581431276759979203148,343615741612568149783125404800753408589,289791500535351403996074101564446775887,2232717765404121563068504268357830702887258270704223808774503020111622685285064653980912884309,79197346390,180791640716103037802978328794078911064,3971604240612295381216374364762,25962128096455789640779783964760670,285803329829580036330057194135986018912,269415772397458143863466829732639541073837354066745954,289786957275600186021736869247859726948,36348583901434321181318742463748710,7405832655303098032862185503273322958962461807224272722535,25962752096817538851017280993008234,200727545634048443732645679314963470956,200727463880430218673145489740817439342,30506011840789780536655439535544944,1140866482088837005447771726044165424415577708630925911790391771137576490306367210079394044533,29856945013238510993142506262534776,29856974738307892383735677410908795,1644360053834293268931615558167771929418365,196739373700178900403081743590612310654,25962752021863695313034909334674047,2831114789719043230672243126990002842011044348622749887382710993590545865880443521,1140866482088837005447771726044165424415577711554553672657954062466127553926117620163731888771,354244615769565360657607717522465987205,1140866482088837005447771726044165424415577708630925917234909641872591905720396957784704391814,3723877189608053087101741963912,196739780467530425495439910442933426826,196739374185465904240951760211743480459,29856974738307892383735682780535437,3723869935610413561348873788047,196739780467606594905823523565910366864,29856964829951874786206165037914769,9345978221271752748628145979753803156812412613054903686424848715707474907877578103583861599476371,305742967166545125882749791263095397013,244591987919657472651088141645614848662,16415090826825700055800632573809323406120721047,25962752021862366931282223063636634,139265927989359986016573697026875662160104700760611073881214645024333207447457608522373790,196739374353872896067342901056752884385,265862475865004573717246933364547754658,3644650234838872628229469379236,29856974723800044570455812294875813,1611692281590009245660119557938603012364967,353584951580955029456525739244800514729,196739373710076375793046743273470859947,29856974738307892383735677411695276,25962742186043669632272908510730925,252563705030939839788697532302248221358,353584951561122601090581810463697345200,25962752089563983933305310782462641,29856974740725743986942751649831602,244591987919674398055338741975812840116,25963197680277837977869680838187702,1140866482088837005447771726044165424415577708630925917234909560742953491113679233198680283833,305741506674584039602324779197553580731,1140866482088837005447771726044165424415577708630925917234908749406944381981614048952520383164,1140866482088837005447771726044167232833959537845996316874507470020686192912029742400050141887,5427436234807343818367428926144,231768049961595682966046299387485566683578735689992265951682103434423351259258917620062913,30506011848044368562078928765491907,350936555684355638941192705867319155397,29856964820279139559226904380086982,116933601584033244068051948837183066426693714746058,196739374185455022285189681470086093517,41216391921714895004714603023604430,180789044280397931634582743388680100560,289791906767859638938543304787067804370,196739373700171646552944082047056747219,25962742176372263093370273354128084,212690516010915964745421141548668558038,25962752079892577412450068075027161,3723869935315211557992236620508,37321971167507476194809173950995166,3723877190198438993646545804003,2232717765404121563068504295330941808378098350379172865147516897685709306928853175419146640101,212690516010925636152086164764332399334,29856974733472189069193388112517863,870531371773006124158287298337878373037490820576924459120059325162,389033224948692338042875822829891221762124099735742262739540416978741856049903,3186960178779687585527405563932389369271441193178632453801892814421153855780166386,29856974723800044570455812831877876,353583896776796470836774495817057770230,212690515951494842859830994535776787191,568964344695393728546751312845118558607518793276243191260781743441197541935715709054341935128296916556536,180786690570106061398862620982075693817,359053624936848659371367164,41468604950067456088833,455767690506018993347861252,2703702151933648721566110948101,196739374185455022285189657278682405638,2693930422095688636439908981513,389921727559772569260597113492705252883556467899549239246375543021447301864206,389921727559772569260597113492705252883563779059174248356709922439223869479698,25962752021862366931282220647488276,196739374185451395507730837582561975063,1611692281590009244450013146703256426388249,2373971972710146969382724467216177908063021,24016036887872484803189796556544838,8478229413858387553070008616814806619590363247217291705362280416468358374740994502983856278313921,206045106109574001498440136028421135298,34014246156852867291167499833341577877925920257712576604813000444222184394,5877887142613710183685549787745752636270739429739650861614939184339918,29857420400348812579478538015906767,30506011848043777960030392468413392,69453655358316969601976062236015780717568824429897621255190400439718608199927791266837043135392095221,20528027078168917554628731442338807,22068687851210498055109441380162553,1481023850745009971775362352316112852753402,3723877190198438969444136557563,30506001937269170889537466087021564,663041005938218704523519676820125649479467674465533368245915670132389902591620878555300565756632474164222,30506011840789485172573072236780543]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4035868985064530177650386675053295164348561670144841767566050217004885261073871638580120281004956533523490978738193946953446607676700057094836747079240833583307643885185220960728403879147404482921819644275098672670070977251130908751742940661189623896546370872870993934159485056308427444693031394959754966390932395728406065635814523035858963356393383382357077401249396829010169191281234864687673900214226488217492896485021973296988598727114936270612997374944892798687445252769666285977280029009349833386860751464726166108304864690979572793927399780906801699386596093725611188408672411078682599644686341616486827996153377467584604489591467585333130951318060317536213365802112813476187709074431795297283113119310452869863320674094150988005304419830980231930210908902494407777584544869149563158697243372125797556542258254513332678427026902571961539619709171793622283941191174943938682900382316601834045202820298739884171160613238713638741259911248003715119824507142124665720130746859808155240568869752090291756828868583440207235041344985873961333585118483953219619433429775242441892894361757259625087561001285966719245740151316515209663977308191589551393197979729866628383242685016766583519570592978931921161554117765478751363966221974160030266849743128869401949649962093789701920783581258036451924332321626565144133554931775353561599714510604456676231533020158043040515291055090460730824575383540624526168793250091901745928836438439972964697671469848410259084745799201254635716770713595404731626436174571908649042427448506972282167039875321681895146268752792534581513948789185397002962773431843630874518237432160089420070045303437186524368718356841918135281961835126212023363676656341183206528558369664733446482463385135459089789577040735812444232190384162153286411893148347683897968456599057672404570701943760100494928189800193202229034216315344003783354680724399685726114610903005787528161704993345477016752901044008976023917795952284705308425157442743604373007643107131089840286711915560301980693677032991869201873665858365098498631882063469634702775105288696048610914221348242378572190140172838077407926217992526440651246739159066493697287882526756178418306175640009354474351358368224978971058762505492703509701666350073177462657050785353556745753201043543459802215315940766774936875823682804354316825252905209240646902518374742531429726797588575966948877730563817748366583297471135647386426572284552357170067236786047226149960303515118605209332490906259967721621850820364995668464084280642867025083438400047900931744578715695452309867695461837714025148937846502919750813974102669881716969139998940725583222001030037405302432922655288172201568998929692582398831035691180148300315290166019660163951867695692069609736273948344156137447898945090794944151583804780064629854457036182864246737574502987953546399791514577233238085064709680636946189453267406169482191439628282335256933193796764744786019315636079366625546762995483477979599705350933138760033277430354747532896937939915730337855183338248710836679503771403419577056432731669638353235841374866337023881808097884558666679299224216059340358711959702775111705329055507492048548563955803476136895719129202394346551969487628855650013586229436312984396205784409286566034484683192557519561872988065896534153755523173186040301607570175812542445168568324909843304510998180644612340209869568066737181311648538602701635847699991667282768766701461)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38944762012252443247195142530571265,40891873363218994166107038874835970,38944762012252443193167342312889347,1034939117771138161687032816136172487383960490735191107249851242936170608844389756576386554885,80937622795192712954531210549331744321224081355637966520235229222458423950670064784335898689560222731,26449272401929003310474641363016716,36348613544294975410161736666749967,8478221252781467414441200095840106990785120034405975868501697568357921603783600714457134268718096,13470597561009150968050791407281576255758310417,1611692281590177674412758276099764379720723,180786691213873569667601768049503640596,2901971893439053865579837921443282954591257,253903155390880393487528392241174223898,3724019843740301400874963180571,32784420099597719017572027735827758891679033871156926600016072459084472176695565392924,976639172229345430687057310543376142376085652892095916097867093862668629214656494806920995876762669063197,40891873363218994328232227413597214,196739373710075166867227124246249708576,2831114789719043230672243126990002842011044348622749887382710993536502670351998024,7405904491031576252080156978052536036300193104742016359502,40891804034950016888066559675472975,30506011840789780482614431218179153,126335341539640238421469140730221026621340164663711621059398020690066484244262322148842578,73926997299119988028538974195310095055545195826336982946028630,957917871879315610108922875606253559101967573994183767,303082807343626238195071916825347628121,212690516020814649356425727430185983066,134472424053356800120242930429734680005809680686172,30506011848043777960023795668065373,3644646608061341673967591005278,30506011848043777960028201499237471,265862394982954168886372903193915432032,265862475835275876673440246468148993128,29856905399157844589160423312858218,3169280052597579674625787075696,212690516010925636151978058582066207857,3723874771756197643273661881460,126335341539640238421469120982559278084053282602251763070608529882884214051301813867617399,69453588510943374288109124978647737480660561930629139292717113717106944598814007221417102367374023819,212690516010915964745421159140854602892,134471353617613855778234573203020751582615065336975,354244615838900884223001227105633672336,47489407342369670171249490091539455781509289518477279167197578408676039825,10294117755913900568580362860603124326523127504142785576321027335470497196286950625707695324737757217341054102,69453588535388801925494488284598201954611825828733444718756365194969309905057578893829191331047644459,4660951425692861416801812085351073918497352280766168343232008974913837180661543805028032863766082188828843481,4660951425692861429025521127279743409186000587076087828346438633612417242420245345345204164138962544188562933,41651368222723841192900765915608031297260848352478125460902994612033852112276029275495491463491102109114845923540167886708223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 291171926267396470395527162738439138875911822732951335691046328688212765125153862620201729460371630632164934248049813862934741504940970267260089974765709876590313251741957174790224947587060095060102071927054112887987109155736675108091417610767081207665670012120460639536087711000468744296931686152583402239851296446454175250634593173271672988416330086889537951443144468340770195079413411916235918641203359213404144758586676156043116896168885307394135451038989101785305514750681338536375932472842468409652270887733987319760000776450538142383526138843954708921700908084154532066585917918984616797689584121475007200205193179702799917867068032201391331368205930746232764198837148684537019815766432541967519424268168455748810738824715911987697704116126156270998822960098026997220455611150262001156898163969719017272315560773480351276296259999087195739147686677890688481731986934541859196599986505208827742184469620639942599589758443618682700792866882027041270773266484055549797451092029313540658048376478496785467059854583229298390112536918984516204326848407949933860458826372165500046773283131453683427482610268739732562467913661041277421582500831189797787931043819088224081019148257831600545883142370277569541086920572523435389729783873681849613757913466428179715809639450045205422416904538138227955498215233702447197103960411518397774337509670994080684487986768063998520044913231481562511655183023100104783666901119272830926658267733787243731622758111103578979560390275584264974622615252617372070897116324685599094035604409409679183615792264835610707891772863893314276943749481170332397394597949420064094243294887832394905064698958324247591866455091862557786080218864140985945791785648750715951064216462317888233988202150367930454823733892459934538186053866556307864423395916795176228369485318831502816996344370566514019974903035506812282993562322125712654322280135683317373741328343346657008171668137343129175946675739979663171603972542965241472448356752003440971596276773905811471285072953987522865377099199935942894426233861661033372972363063036615431731929621076418668199663223331441697350172830658561004098752645954978787065130223798758398186712547813469311923689610464328130879900727216000601684163579237876765376093673976327744916721707246681199969862573478714130926858039106899358427847945523031889210134276210262888335221721976413190308641844295366118197228528828261621038069786066682305030886027252513249990887712339880741988075027692485934149703479690003612621268315190341801507623317292035075264727589103018496145745601375866012949410924311616625691083066063323919580343453753211458009207383610215415337399426081069006897612192571265931419240443755877829118742234563831668043201774831803358041455917581988177984691908389559018964968714633400944219834863010184441934546157450431290430056524670841942782488660141660058001176005606327995109957204254394140237528797086685465086091282187947264249798602563034440825148813368086)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [32300702005673331507309999621230496557669352534646670679212539186934333820710129311308,1034939117892732833148675039089125606064564491077646443074425076800605615395558698436318568034,231768049961582113359638551903183069236755339310244597460158861634950253020428899108298339,212690516010925636151978054180261371493,30506011848043777960030401059364454,38944762046103104066176495039061608,29856974723800339772459163562974830,9913349777688244489264323620455090437253755977855531006054576667307187681783342779370346641464953,197410885599160213933145639611781652094,13247339630629871858390351589822726927346474629,30506011848043777960023795399171718,10128755161854237961440890235965167675059628646772488206941067603673921025107616903797990866365152782404656809,36348613544294680280292950354697898,13247584645232411431826389220323778929438596790,2814859607507362968965365026380577339711159,275035171529231739325168303589335417937135364472553929788473799456859131088094636933422777,44645758369276766160505156837008105150927386333613467524451774736558863349712107901048973487020471550108330204891,305741587804222453913786512211288924018,365738052561115268386858273334237805675575347610949908542614676233564889639244198441080188016411621333996605307723742,92410168423580349775271866311711795641110904078659154817228769,1647137757229449602932742773963955126064883584352089870936103058144658133246884144976569662438858113877039502558331402845270019514367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2010897766789412976752578272597937289891260040536309025493434939690326960228923714086887956351990047314585407997368383915468035731069201163019832260336150190940486105175450588754208546459639345074392073500767096721194289545359478561396994564859263014198863379515494793786234336497633670376215963369913173436760447079649184292809864524885982137671861109388868192046688858715192009069612912422355373629451296919351291305415905284656476775039412416799291090794325432018628221228053478845860237354529791875886577679317508356614857717807150492530273479605859760660308228862968959234455461580384904738112888778193282832909221317454667855614446279843692543073316077269342198225594919530424517327275527580593093390357770926387035219220197798209699211445350578006635745495656812779383494763103488207461841924470267912131763161787329941818602565371598223717919550752561338091756629217294180755663558912479903178998882232130036883548411447150653393503832363828677381373195573252441369216644813340325162838882909715059379877531377874991256290243040869669883498030836721799247104459557687024594717439591537937818421898158395141079712449302881261507652957695009800898773017101118133430253324814812307542676941884388210106268639604450894690454425249673089770437595445283052282792963861744827129067111961321887061770123285802189775744221720098798248731564775815597102545967447114329744020042022275743673745807123951146991851411420765753816688731740183926016846725663799730780168153844485224088464488125286085604227433083136687285610439858090274158038874391221427827583024781185809523387950358446307591155957134345405458412487688282457982181239458283577986514100410845366420668574633547816826236273540031856768836009544720827881487663882353172957516824913725697331904655331786472392012821765453671472561670745944592477862127454281851143145714148725438788701015591076668252260852606619341584905120247732136827094698043983218740711071774273583242115369849254108124180647446331272990432339726004048677447300332331701242496959473703206462527653502646966081745444365862190714219944922883886410781744881559688969416158923899306887292923669861595761107034611250359548599349741303429604507449498814849005432681661631386441508826177069121632717467582282735776283008985324032346105710881366095283200772729741794352562964669904914570260256503870735843870824347260798826972917136473434669970122592494588676939006934879771672718625091255818507383717980574476613407537840968991871297287546874702403800026678954490362792157691851343300754448376572288103049776918714089948238994060486130391446219102787578102619654300676186385722106714834716288471768739544797786361909315862896760857879279372079469248346290217383257535465674646413094456842543832364483492585063291724196033368308353611196975678666442779474002038578594502965666171257262598801)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36348613616830967290882857672155179,200727545178482882498184913062997467187,2249014053214797451758651860838216431784879460857806139259681621383464045148812467640779186229,303084186616814807565170953410467602588,36997412994931793837440328041504926,4753995645838190642141626114215,665273642082166178446395106836702136821151564367989925171208117331204802016071871452401773079406152097969,69145754588289803814383645336050564743205749478241480869008425738661423248126902637738353670466399937324583592114,265862476172035466043487901105787510965,2482854357028740152473468802026570443399350,4536115777825355249546074103991,54455112777958980427960,231768049961595682966046299387887301194643483258877756474767394085053902007704615828889786,484814970777868088527397051,19148456740462739592814643741040828,21905774902143333542426947486851261,32291319492581300620417374741438654,203386325559850936588259100740848558271,23853123972658047252902510973788352,3644649027684030461684249829569,4437086614293694133112160035010,25963197755239945819331059543711939,196739780467530425347865957849767321797,3169281252668745956693143199943,3644646608061449813135206031560,25963197755239945819309065552830665,1140866482088837005447771726044165424415577708630925917234909641872591905720396962185435259082,1140866482088837005447771726044165424415577708630925917234909641872591905720360928987685429451,1140866482088837005447771726044165424415577708630925851887402020628910238284651351450220339404,41216362206318249093302270859583693,3723877189607836879129082044622,30994037522091017821621812698259663,5268813058533514346204580946128,5199430377267353556949168988369,32453905642403350847595833983246546,5546266388730122256313482354899,5229169955971864506967905411284,5556111869978225804651614347477,5229172374118651645804191097046,5278658539781617894542712938711,22068687852418981315028874801881304,32453905642403350847562831451168986,8478221257258651596468165856280515097868161378390680607670668957526943340920534863065799726506203,1666138785144305195157209197622216601215196,25962752021863695313028312264909021,305742966998171982208312261200453181662,3723877190198438927662693785823,29856905399157844589160423312761056,265863855375866753692341680591165989089,20121338831472439782021949282230498,20121338889511505961515810343231715,265862475855098635551324661907005350116,35374988619123491063346348387082469,2003795266946496588842850655980383863054566,16414829489969284127477428128339126327112671463,41657524977319446616675792362226858838780171886824,13202955910313004274641874501230234908668207337,9880080907616297968082423162760222695461923993608150209989652004694631829915779392603732142301418,116933333969643018812124374463653944861820362957035,32886730854124797821054468377034102546341315059951,904041075565377960459003537359928567758685729022288112,1256566253950250948898430694529655756921417680594671561847522547242498893090813001658379655929864829542641,904032306555553959089378686600246694100966922827079923,9024291662490232913635358551379015227388464197112521826549,447606166683197760683615782468577704922341420401486074406953394423,717515520338587668906927464324432694857267996794264864728275263736,22342708099565453941660230187277626966688967790334975346315609527747438242948569997561,43829788191502278697210,55635704398676391731451,330041766593454182076883196,44867007741484650152229848714682621,44867176101329992963947234995577086,2003795266946437167717275608908047674515711,69453588523167083512296413697132912402217470539727275569863645725606376852182823446764646255761334528,46408252841299297150888686034963186487985784856833,11770942771933746280095456149244055910325951070280915263746,110355506171332270396682402819027104447519955099907,883690587417443010141411715751191153053456997543196120488156963076,5797046794722860128326353770934429125824163870228904842043767285883141,4753999269073820613670762750215,2548196547170132843281724975987733236949257,2901984522646476960621228546986305709515020,5449921675389491559711965253371630777005147611427650082649141002362666485448640419300318173384109119162655014,206045106198705684326987515821158080807,37159692092102476203906832300876072,5041201361730236097944676475186,2204199261735438747909863467746126083103443808863776843468901652613884785514462381578692895027,9913349777688244489264323620455090437253755977855531006065471686197241416548046750897913781657922,43893570916712940227541026560745795,44542469367490657957002076502630724,5449921675937105333832868715295205800967256630369310332302910215645430886792150973985214116520610859118076313,29856964820279729837022864038470042,81210161386983176079882215190026954538330684054810257315021834240993327491183495852647440609137762723,36348613582981044467807019990557092,24097958833301447425773591923270055,388070205934956382462779818,16054312505961528946473646956244646139905999317000717543938525204336993153797375052740623810732463,30506011840789337598651277476897201,5031294213900246060768500818355,5568289091081287881602718479210822204424020146156671474027452266118092974111558852267018653567149088592648015232341483964,5279133646005376947520297607623,69453655358316969602102054885497770265680169016470433421338759253974265646187336200245062260565844427,11304812606365147435710925208269828936265107053592024752592,2901971893439123215611988925883110001844689,102823141842,244591987919674398055284643804702351828,25962752021863399894898354881602009,68036132020784104645082,126048801236874839409312344609042150301616386720951358724792388694870761128396535721193530286346969594,99063210491,76360514105272758267020817682276561548988761570015355876064836375649532762689772724780290297205390132136898568701,25962682755250377395092883033858558,8478221253777267435850191087867158324044866368983239022107817816638796980380238716159184311788031]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 22899054935925652851034364013972308844365925210577207075637029156446695989475449258368466067379489645062533260640503594480173317650582242764231760051192627402099779080855273832269968689819601893284561651781587809108486299721403023295404080888924574138687335253188839857512627846919426262893935185323103130049981612753624752152569206038238152425092438233183875214753742547642342280031889247992173527091332246745415710884843594978359860695066192511842995331500233655411497631229577838353564229191404746611589106505098738032782386696864935139626055603922389092098692467213719615271177493406827795337528121971966334657095414931527809748026061491550157746218700963184456472968672494047598686943060098678499994346291858309350224590327403678737901265911008002620739071128844719723674536620686231614412560657154726180913290677270406011901304015521790096539430602443956102630445064807178718919498913102938057745964793930601551888462802708001209832026865681623658020097189702866768979486905442561802449070904510424608742047245995297715506241333577398893438492076507946542847926054347884039392384508077954210836622675827026754666423392928165080374475623404613919612869418751063602196611253527492506497641735279919175509661306611971390816570435028915127477100270208769642888246352499993564142031351924671062347119443689722884806089485130729431801837505801227400173990039114846437553679418568000767300870692850773049081203579201085220535511745114305449884934817399416109036114380516229652546188928860237109352348520322587620756537242391810096923749726758754391486827345048549851583022683136668089703079796317515827007273217330742435950598842317719397429900379242226833712935430442586895886772438578942046292397607687592863866024906246703694862636131460574737755554062593806194480724429202474824141431127410453865648059212288011512502281379576266787015974414648379844756018684962599788155051617893025518595862421946910991926206840393384955409764538716234811245583237182878374509702533187829957943326390490270884057084305911176001622265342076030469746455200120759390487782932298870319147764634600572216771849353422036646431853501510597138516383203888267844227501119023081574038568495509363183803968015925300729744893445901925886910347759717266701007672788916228014087870915525858485447586132209111067237891912925076200624926253253192911575382807519178715721294923442947923240363645653637718415645812432319999536032486875198511527214005520258698162810206413266042648617446740834501139168004527341797293351697048359808013607212665362792289627984276977337704889915636077895586762221731767941621090633453532284868061263211461589324356853009151151772820348821912071121349231854301324242669661504923295694187637866257855936264598273490018943592610630620143535731984513801203697694127688404600981540319491054521283148161269069125069193548814815002923042217771944645743293049649626074320347960878525444435736872873084164153760365695243557034227781439270601488284881479540728042284356966163818329463820453312523841845566109663607532633334138698220333028650389374890067651372110203134505800831545419465446282472990408011156678959007838208209334784217720836850622498877089911393539414490027054052917541890904142273269660997160814330981696486434277874984379675361461966778851828149487587663710796185688085336782116360816854181418659215343480)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [111665537269694703665118419022954897922,1644360053834293267727412465343777556865546,8478221253777267346903771389219123139998290279853744824213866323909979852578907789972665266184715,212690516020814649356227553649929003534,81323278150496166926111800374534916711177148999200346295438069284042293032961310628226595110371449347030374687250,2177945404801116451703865372547618703942163,72151925796941502243122447248986808300107257351961105762091761987028604522620594962808729598898879261262506730004,72151925796942049122553237875042776417426603731867288604641519266512392888553027418132846170787459074157231317525,8478221253777267406212844439008977686867256492505792043080952729636988706623186314785344375071254,8478221253777267495152024481633814165490732759022669765753545013911345691805309981363369794445847,8478221253777267495135739010418137586127952134068956635999344951546696823126044032329434062234136,8478229413857051953381597171359953318883919056103722358059656953678741820956203675304705696834073,8478221253777267495146596727450814968830252869100387520072922983380143790365960407112998866493978,8478229413857659052235423636859754796053874080155621812535833471501926477011050885406960203702812,69453588551685089736296358769602895427126082130337325813616392518094155241876445723175543977686442525,1034939117892732837671803524921789489797806092979517843592783852802190148186870573745425195550,8478221253777267406207414476159299500423627555593846800361480769224124013530621696541138540929567,8440643870640544810857946681560529875792618332461286766412794546780825982897182022561854438460728489728385568,69145754588289803814383651304293652077937779543625857738387916739130684098621788083540791215206408641201066582561,69453588510943375198779652276361940885203747711342642803042550417700272521593570443654292821099258402,69453588510943375320166813455932148772381533139957885227848250906084207240585027054774633211271160355,69453588543536945830854666522265583461649199459256133009450407445589560873932284384906258662761275940,8478221253777267346903771389219123139998192176193886581297417977851069933567575196626046731526693,8478221253777267346903771389219126431610178328363527467032603358105966628625030478582623840084518,69145754588289803814383651304293659493154619217695028730664198897058658108419165460538474273283097022950470165031,8478221258750742737331009140633919819009032233149000435918199847893320429879184147813366910525992,8478221258751106987748301464834717218116561642943995887200522124053555144706010192366842887119401,8478221253777267346918246283864741312448296601946252243322563815621595508866734143925170703802922,8478221254772035414403853014503693372010201005788129705441302233451756354745590909779359951856171,9321347339728346045440389003089822684775382194993662022085600027502268381995816180605381867508880722995814956,39667998420455758853551684635665498250577506933955238745130820549194730065213349444231010536300894465645114247335759333925421,60127351070435823495375272927266087022163812369389105249479229725394305884253911632974129996482637761535757361710,8807608129509527480780424545248829933618805105416018187732494521750598091532858938894304431691575209381437999,1030352034990337547874207017162529977479202383998336029863747872511462078392827154592830648854948394148400,60127351070435823495399727305750385891253581345869018527593984703642265299262140892081949467698955594881659150897,591099242406805964763277190293842774698444945524079187964829438000515432164505193479638439415952080710132012668789298,8440643870640544810857946681553114658179948672449751345937943962231789334845280819995713067594144027259281971,1030352035057148253826025491819962459167653168924502105204980015928272095256484839477206687421100701360692,8440643871188158495342800525447131625500195880303271564389024357338575459240792046672762050570624490732102197,8807608129509527480780424545241424669870466547094348863770450522933053532730932251885633886992933415647552054,1075146929900704348978407044180726114474266090775356393116911454882738442040882573851190311536935265477175,8440643871188158495342800829041025414877166699682838040089347604804309532626575216542660861221839445231247928,9321351819491303499389703042298965789555741661094896648968518602096497482975608907611150463737341455636734521,68544527687103256957353854478038901189227403270804543518372437256222598568598301729449721612124381635728185074234,9321347339728346045431934386565122223768554633966739477842068763539136718013484979351250047273074484626694715,8367251914929029404624212680571386716550109986095493529125956539218869074706476887514494497356720044020703804,60127351070435823495399727305750385891253581278464213939631326929756005361256640188106765564918897178395197678141,10128658852009237443404007758661866282049838248378281094387338414620030716494415025623713480561293019494588990,60127351070435823495399727305750385891253581345869018527593969736403818933069282153818466510449617474418370519615,568963797382029457682686341763888751350723516067915790646598421020182084091170110113398428196976394871360,334955235183432349224998075418097056317656966854241588024167122235126586205430741446260739179132367861415470482694721,69145754592773394393848227375443543139649267099798644313710785419851296879281143429288810727168281616368711868994,76360514105272758267000447322513216688126077113131262094454321691712873400183411320286746484207756765075064595011,69145754588289530408043053427803149983844785456206895127200540025634617933488457221394066977719576616004827062852,69145754588289803814383651304232943675055725510159624553799681773298108884901408723501672077402067882288403817029,69446368038885401280234701568249544761499127986858789636742921148747094745048812446136487798506891440460837003846,8440643870640845192185504309606158699263612133199977791117425895758630761567405882066731039802574458939613768,8367251914929596796551984189124795682325713568427779621663766902047826329436219739655390147496056325044019785,492563259969010266074314566088707221929552220439392466011234658061742431478465773827348239071166525311105660759417418,592299588153653949830488991550492844367228481495249502954497746361506386874651521445575883265946033014943463604593227,1137859782681682864387399245987710668727907523550396776532825063647826299632765946461969439097048375861836,8367251914929029404624212741190853130229943436458601731965438574017928461298616188970890109155734133189747277,567703696294495063393679081145515686049180057630299006704658812899087625009740923013101953729732203488313705867879032,8367251914929029404624212559117522053923252192907138008489394400133392564306008645253873368556127662744117993,27988456271915450454619447159341568034341054994954918699489816902592426641848616133362,15386816557235698170082073316533465612990281543234901384439308762211381260760567240878915403752181,30506001937268728167679700815880950,4437010450491282843585693623052,36997413005813602061590875504648998,2510172651528367620897641318420469203608360,2510060994916229661596928086083300108313391,30506011848043778176238358954812209,68034871043677990134578,253903155390880393487528392232583799612,212690516010925636151815924593944470333,2204199261735438742481336046482010667998398260764361672959023790782843398645168391823274844990,196739374185455022727983607828269146954,229288415268118408512777749930488111240236513919335526337353082491441595836874326991283112,30506011840789780320482649636119466,344809043535585235242826687411526319235190477110847648345856586704817389119689294061281989657045037755853462581650348,536908855186160335251601994061572350406790797746140457429988687728612743866602212806570894113089223015800888753234869,957917871879315626062822910633974637382914666137920438,194387434737612861030036070161658319362414793204664,7258716076169727321545649778172901950622073161659141170128,883743013771136959699151272264453783483364284415868284104408671185,168454879406279511885324960224609093572934192178135,11304204986691642923512835742054061997238797829633346741210,4565910936123561205517355426779,126048801236873843305689634754679460217562698021920161115958536988216705595364034515955040837288698867,7703223194543673785903237270123318191101600920569433938074718120091915347603070105568971535350259164851318517407760963655359723164221528654515833630099673031679]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11028057701045027583734156537081792501374918051177043819127732530244539518358025129603713732639387522519875009515525606029637547945734945729356184799914177644867747679062564783943096654040827056866274962264362347158232376029056302501492008404026917997340179770219830811972144266193600307217302331161857172647725388903508961468218511242394772042307923504838726236218261213010732722398338773190211772400183951894697341967328286969276738578245833328423647793333422028881688602233633277288051183457310118549385769009428539010813730546534185888133597133802013063070093318896502907796775826215759087832429863482165702290311809045847228976364030692654548096669078311043478002155769465475929431545965694499795895847863328327742018135507913482009243265590069812003486025690304067371867542360433057708196282572968935465675743852122067959656817670739024589032989783398603225373082027932844794903626478803870686546135505223553277138809903492185541476566915235012309319122947175431174963788984442433506742306439418445890090306308011328475020924051248466381900586801209654004006658066678220922872107017670500599780285638921249661965996780443892068815218355396725691540273664959406553049990371026660803801550289076998406217602951430531871135370781871756806240477100586340180447458118343999388008441156277397042602068311980073636630416802939361146062090558190277329090613445247868679861380256854247977419719214842219846500224337578833561426849804605313318293769344357743412265623677548580202588097131956465688823699866356557645410075099778641985573745709502134728879411173870870265970303279521219879257562920256854238542936741029751722476121056193332712055802265918057581660395625497839525402113150143916508564702626900257724175453223497237011292818879699273204205691755930759232683734574705537037527485350714584806335372343829407857789515577391404394227875129946221563260508492448332949774221526889101857295192037725500929945194324134419622452663560508684895281541992374720921172889598916621399614359069935525171865546623854998938479448712496964611266385415514106488676064747939830171506551487588407185323301089023890423909227732162159042743198563449528196200576974198982956847175095257781024174446656927277099283613083840569347296182263976370067116873624323532822496126276032365084782104688598788682355324864618498761891170839215463373261192212050221500978139885716465287854125333993269225746803328439185814369613911228375128969180445288612607978630521594441815128900133995942009289026926413240080819831330484911940154326056540582014680005264271776315090436253836596797631762586334520353243271969737522513393631196471064846155210870524623166205949415556996702092478094767730936014535598234277093927703719885063602921061574743788159720379323912740066158043304413433584587559667537448822233284587587103040813220986532621376019689129657196693347353439732286248022934583480202144795761512460558379492898194372823450671006388059617811376177949944517857630185195858684731083844502281113572837028997485490019259100477520973738409708198797960901439998813356033931382564068548318947625150635790459226163801822209393480766044946873182148836537069001461243978379188837229320980589528021686511437639087156625890)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [324960408344543297455882735675255530963749489360916458655521135752516327673176120277668505334066970417439361385859883565200811058,64284780483442625395964152784056235250158006090193306229417054,1481004569150229626816968326747570483340384,99389828180382568542418608468330082004716763587681,30506011848043777960028193713595581,1021393056021610034744166572151566052801208526984109008004377175602845115859925526149118535166813106447550,25962752021863252519119547878778116,107069505600510984579191535567044435820739812610088184703984977,21905774902142890748511584419685859,32454083870705731396463146419365350,25962722369331634455210688206874087,245254249009441989503436410473100355049,10142324025361441522929803233076716,666178349771873440103419086538918113545657833798135139573606302127883894442932867674447492886513798792813267552151022,60127351070435823495375272927266087022163812369389105249626364264555877580849171685844042635359374837728671802864,960866084763298995719095220484887620528316991672526324,212690516010915964745403122748622677493,40891873363220765341770689898259958,25962742118342052648240021454497272,138898899253135115585206961430254218049520527794618735325751533985055837845067035827667600653120808442,15386816558231801659413916545422568496356195592312276301792578190004292733060989455710734600218110,886073739766812417180784222758667334173906634855785983]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3155235302528698408284445046324849349601086748830871230683937495013618286603502738319328755352552886551939892193359623928316188858359287908549839231525669526004133177128327062605095679750324203256917230360288781513680027634955281990691915355370938793440466065921517608092698309945892779312756831360960203907392475434101990998131206519527302443039833696002892839723748743647555737332853564969068182333699126820732070687383926770819636322043780488932100013005770797289476755528955348314240970686625149493184995914328476366656746358792738910883085595022542374973189607527007581486180466272813641842729869109322320637830314855831446162744795740701123782749994501056640838546340258061612458807231199328399455725686159279444487959854874125846697338740521328111380139987786352641306589689183453816082164590914763826919253851773020628794810271645252727603307510965043755870494307423042569205973350763482611434262928553823114032258153782043323661091840028030632647762225012926513832214628541980828604891541505505620757548815606213413357696216193625573100527590663120500336050302264437970741998814344594218193074284577799873827797895362928332434755365277295717099262808664689594439979823091613647478072351815790126454984265211107263022973522482938259218534019179593505024843575783946805413986664920711099647565628242082617702402607482588765846559092909662590549248994910022287873817777893530559943704894957091256282667710308375941504693617059937044070780409895584143699968404903360652185888376833856158753910811104515202018038393481045111630483538591114718289105216412246360327055225612584372496265055492865087415496563663359862898101996376041485978443851453987972994626132145509147082995361688274002902675795582541006880116318905684090097828549740814323517266751968553538236188930482994164372752242111664898348939770879454951738996697280133110215602519697407728188277326749621899892329490546078749453102606996840149445557233484635251443577142737971673911050828298310216970351246664305546412118694130758393134522559285059821251190247233666444631788003449701941327784223401274371025584722968277345548973430318080482806219892503683822217537558771464248196763525367971075898382474360240561193813522240028131495560869434945191911832887904062355534384981917297826064123161452669242100951658347910578583415279695794426686378092978701435641523518899016591819868561605312220797302428830073035845900978195024694813522438835517905414552610873207728444262581334673298916801269370698435682975210676428306133957443752574053776558858151118517658396528593711627078250241071661140775728096549196842915714052756618616900741586489006635956367549426549712308992055629005216558203969629925263434108569885900837119998890792854952590633486679639923325128044333280625687832383738814519710342194855753585624937248225276492964201743026851737840097677906316727026352694871583969674992983837193232206243433809)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [99755203720420942364847687394837394323079843390977,4291490403987056020023611150779023479513543171404950939140,284706037646750979804315091411946665553356689416163523608497464844,1140866482088837005447771726044167232833887692617133034132797982845559027752644499109375485455,366252112566903271843007535672002120038162586438727088564339099533444664217030067278566970849143743371498081049146728682038076946,23237964558637550778164853645565588445547963923,138253991913213185178547718289151763989,69453655358318461753980967909362007481378513054513802470450931076708672612474143630212025384703403542,366309541181893057318069785,2814859607020515796908202152946819127158298,11062487351322253089309488979098307659964687900,568963797081648130125786848849933661259172322012231058467617836949798891557928864186163015465963207370269,4660951428153585317336566572482657265655238380543875385779536753189548752830062167055158018809320064417900062,4660951428153585317342534815569991997685303764920744765270537222450399247715507969492702758818023940900890143,4660951428153585317342534815577407214524977834091737041552695150424409045092884967175760835506405690304472608,69453588547611017783568101045609543245455270397243809752886068117817649953119717627001950009120892449,72155595394727085623287326852457973643897340760090595039542269273166819599181007232079127396278601972473690957346,568963797081648130125786841434716048589512310476810583617033287913150839656726298044792148881500738266659,69453655358316969602042758478091231696240196563319150985029484927834513610804602003040516161428104740,568964344695332614979630735451683368836720163997029034697428394699275235167952975093775125361964211086885,568964344695332614979934329345472745807539543563504735020675860433348620951122844992585776576918710232614,4660955911744164781918605965461053709172859937707320088139217943063179907070853717512214720690999108546176551,4660951427880178976744658325067897904691216345958133577893823726384234114384645822768465271985998744661370408,4660951428153585317342534754861589115631270298687560177035571389875185527336147930373564954477265028238124585,568963797382029457683414894478757132252973060703255763098966814754577561781788369062764357311932418598442,4842031312568456170333022384548596175907964363430371138832727992612329130138760437988350961202385557722455769668206569003,72151925796941501508868752523511336287829744091207324966826619360142657030117547823765867245801354910228853925424,18323798731627981576234176172515414501531358592011415388937965202898638974088990602446540159362610,1611692281590009244450013146703256426686003,12177148891652947066021446215027966631687071284,38944762012252443229207136328721973,29202624329556531123944110851106267350992425470337826997169512135839727229954583471671,171958756350984369988440792815272807450700748005267325841423237601655017735355699586600873489291278414612553765420324966233122370,568963797382029457683414894478757132252973060703255781057898934276712620668667593480450102844031506687556,1005714842826345033914397471552545500143321840727184368033212233643907536200365223482155903461787871323721,4660951425692861424949956415692302600216498717078624338797071414618037770026463851186260328153354867927262796,4660951425692861404573131086023697218859821066359826527951286552547027421062010792315338295765647696307791439,269415041646639487052476478322663701749358368716334674,2562387610756998407313527433853750481649912780048584592122089904550793084033471390622674765931257626993442036686438639189,1128518958004951934338562918291291291682761550543824473,16458891953818143569227199245614054489710503520,186770164217064526460952284630459393634,164837902445131395984032178717397132899,690804603644619989611093494750645756095818630802602509105616567972206359872533711803649219148372544296870407762454117,11330096293705026225103510946061609143865779814,25487344889370840523270185450034201687352172898130332579302413440491115477841967357595477055850930457890340356088371660105691933775603304,72151925796941501508868750534036265440037013369279632825778554060820328199565539981792602259750344583357363496553,8807608129509460633406829899174347903309733805098259188672672691310102199880262927166685920180956227306628714,5449921675390225813411664872033903642870722813965525762468965143923533600872026071282408487605961064542479979,4660955911744732161626150544747233080683703385742028122257469511355303607314914880377377056805737460570105455,20991059103942352899468749528431505535996344792965148117310847280602372537561279928200936496911866440241622725518562678646390,1005714842826414294133696414918095845714708486062842008298930607103688266371217966064992055530507915601529,72151925796941501508868753020773901348202888154305875471774427274896745660139978909171217627583393696051051472506,70652711621641112197349405612018191998221161387483054125971286296013788401361030759873690957443201080336022021755,56692465400725664225473630317160648358023252657739813848014926311191816706775086266176725725606115860255242240016855562699958981826773149306106578744781750201853588,103857689066296004630471642159455221472124500695698817558062741,8478221253777267435850189320966173652326235506096404249015262727807625815916199449590775798670999,137754246291051006773520417238839767760626071479961,1227450119214851016549254205097656119969295321665896983149252763385507431945709874291075012686999524255387,9188691116784122632900050044040549651871704733,1034939118742709779856162588568247874680015381532230468935831140600259345375165178553602188966,91661331136556410764983405551474722851180032174341036154487229842931668593874269540601769053115938924989071343274186573824350610996804139647264350119597,6394115464437995761764253622936375969980659844191598319621378564732026643884382814527833817631904869392025683987820596719187228216968427816249042680,1137859782681682866874015428036643879504818764284500977035105817634564886835085830927766924159715253528479,1077386674576124399231297912757148747071485235755961308099666917697035967653476660130177768682261177280418,3515202151245782644309144001939143128455407123116094017130703661154224641360167209593772998584200039339040150003654768750888312525794505644156728986117899134910,568963797782539250626838335875670143405413685278119486348065189662133161288327642872926058801129854379988,568963797081648130125786848849932004786129198942620794536876860289651041944501254448308631497942275041247,1062404660451531703680684705013056810634448272389683944331006599536788413353007905258781082539538188064698804840441052157780767827760001609614189581947824537119515592997520353890772991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 101902873687779682892665057687621568763887345650623371761090154281514419888540155697306981074367051250820879912498216465259075321596522772647847205327933405181966400050815465325887148704112610709830121771902396255782862629209367223599804284839094798119310006545876530136113040927170616558611445906320540757393085056333806626217992897553923119264059623632275671249654330740443091584997773080950697161139653002942039014078919787595980655394388327766120407862062764983010974116401737939857593194962635246891380174191531431485972019440534990975845170708098949001789804563852487227548487555674514085327430766008415142356115472724081810703823330835084333000869439467679049960467485598263901068732867112453343927526376392955582702291920385083020109983078313119500274679271888416384838342621766645140733292161044623105182837055085503147968502926954555624047159134071515110040210402308564412500683441064227365230815678280812792616400137752330394839474731962325253118014681861151237829207580326520596793108466775737575873437544210854407758378007258098819227222657139589688752453500814959624533312014338456707490710721881910222153565224417855635360049769396225358497145133821371159407847789133451055470094264003606181907437069808649592901750829003062858506945166487251063695321835015062637639106996041691351654359772467443929648590870734676979661454030766282772002667128660747749195946723702838063002111207277524102032088285440676737878697679851695586304850738902406260966263718554540981560801417633974685506324869593865152678589067637048351134173819417783709032552111988506425852107140144366309216294196416999448507712683906468920169665929075339953794103704919389964583718978761581467378403733859159924721600775984364651482415428681713869101174018469283712226616777817694434219366510414785034802595337236272109941923254494327021226737662594698432041356812960215203413890368754829643907726896333079471945344062471514839384602550192837728472343494357903697914723735560182071981658526274170578661880231284044102998727077781984820087293584666583997800831096026287770664657617896971372394400142856250018975759822098504075437822835913844403427716072344609380086953246292222670740013542398585968299268000755099348709481875369497885336600885749466238480637255042397589783657379134665628757240094364247602923699227086736541956174662170932419377752120109384446114195317503231328544017914067678226914688187133674208645836532469684265294137581637267891144382424856014917202917373179723134978493637264522113629868162925580233150390619799830297962453709441265975790790988931096365118483492950018592761810574213847999396101661280644902045627601005483881354144603561616667656120861802601277166374003999103582018733445826879501436852964779942784178997190209076059290581305816044461868133334538856379405596346543158160259868722162048442502858996105157240323267157465865794442576256989949659328546757767993182623429358105376106371610833750735899391253225700692255288842335187617977643858424064978659848431235157132470130176087474708334251098659128)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797081648130125786841421144896109680264808501864905566270881227582429798037131026553031621934688262,2582562669242631330251227888876026301833993939685384477297188516229471179908187229895056276889825216457578640933377910826,304680891188065929563777070,178639515711164565580113925977181472887691353328723870665192239533502560715973684791260597248474508823702111816195357143966450497847902185520,9321351819491303499381248425826151040919021286400247030580372835714451274098289031287383819346384141848520790,315254232121984841896125769502216611074770059726080439589501159472955103622270776550074192889156678039830957798828205,315254232085282148360607579175728557319961088702039573077690542453260486557419837856148817714903014956740494957324502,676028851321005657445354193301458160675410149719452362977519750860451796727513960204745787665804009572166679937525994,1256566800863162471286500954745045453859627253186765216551898613245832191290477469479565936879702184863983,5546274849882225553863759472880,102246484689149446087914769472258566207296702359013840019106085,9321351819491303499385724456407698353362427841635480309813988736735101239406978265810324290383546969038629231,9456637649848261047737182394934987887930288529,2941499085369934520517666449832,63217439556485113003447613477049874019498263620009,85140187347127204984510510930932219809513337301418,3654655306988344917686420810157,3772274711225017523920396389952547337862921193639476376678867572101427286640208324,2582562669242356110417308713114814250132339188602405465629555006368676607044831709771800408628160744275180788030449494487,665273642015408424488728533132554999897102464264785793678068923119698263356327046180096309920285467978200,312791155337428341770514102015267076339222467691590032274554948042398209012162603101763571251892456561971276896381402,38182550829008197893448698083275548450369277156842891557181318659932122281433803812220317968864922451711132543465,455768723667826499756599787,171958756179495754952447996136910893350882056543970493377010460922695238650162929974294406403418573449047645210667533090513070575,38483182627592176467223243030217609342376593239475569772094428282614865411579857061411340567145270376101270628851,29938936276056856999527197572901370,11630828274860828490180178304212898674044473690845799198226197378605743508583047809022812896052743265437953789165772013590931580133681663]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 108051408636879496447456435487579805451438698055411042681285223548558708075645390644968338276894594718070429536649378461950712139162580672412239133504185029188582851647930932864068503869660742959510065757598277445734569721491933577972505183832855341153363454273222800606400832878534120898973420275214709181990618356958084175022119415300653595437048551212309089648019084270483137569635745063434431070707055518938053180221010781232813324356804694788889981802781124118715837406258267706357953733319135218718107269348837375221994385011724276853458698558570514061961438239655882041878039654587794703561323850760015353860818113071622738201953126719844440676663197725406304523128088814525734776467962843127968155330617023081482545290846603131033721825811474179040371183584909416945580343873575586354618506330360545402121817250801354387499827000639432887264835983895026526576926688385955289610708782549098201220167866158115267021002530025982569755392699232560276446528533456709842555203962839720207995036297225595203647712490623491998520219788818845463556408103079419912201302589796459117078393305104480362892126699989723146821156400610511201047265308284584916543153081091950400037667041119960030455299126333653069435440224683872138530351668845273282862191439789719670802342943778251590397966997821177588883822402871709249464669798974678881060405988588188027604240318774580027893984705078424748400234391290046515916934988257713593432137408146416662953636926949570303669533351470511272086624126670352288152052970246578649955467191662173557359774464933949120408708980548677129767424577133789492252715742587074002608447152269574941290271854945074459781441793118452910224256416146402058292051950378867361117065062857877825041129735421778744325027937358592908042878151275536320362204655301707456105364969991074323132366646632832488380905655613750086607658552658783760397766699017295465905321824453384110273681014207914399241717306912550345937820334633301812988211819585057967919332902423817873695751063608219842478609627988368400959690416953965762802970418520411501205025301022568431935205418580338182297692595528657600425899979936482873932796084668629426217684429443757764872271706921193833951941600331457711287345830554642405968435177883668921688659810033208355530102437358433205859092736033247343041879762710203704592687720488603921983129404880057248136159322117944894158001531722059661911664207876211307981988034577804952951008028226969190501423653316715012620014732679020882022191015354124719402874613122757183846750593387558023259364672939913670004616780080202619690397378259419737029498741125484921058572690195907287935563068951421912599178030620286155645279755527639727960244466303295892542438978713761998624514763672901439381393291798349004225995474216276453215647896439649907136260617063114323272940016839554499165115251380066326575238546186360036296940462659718046530429316759098805795354567511464)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [616642622494273803130611383998711257216842097875855900,167496358476315308986971961634729798182,30506011848044368562120718799252033,568963797382029457682686349180010216721959219836938700172819296534258897855342348257400009166338683677251,30506001937269170889530869017258564,38182514092714936693059217749313452469896944968500097521441629398069461424623430438800009767939624978897235454533,7405904491031576252068858053568042216873254271986556250694,69446368038885401280234701568735256451431704475507296094946989172705434950796974198026982772328663675589384841799,29856945022911246256150563133106760,312791155502564728174037183638005830737051023115040269853649278602609628300295524888859553060619391643419857326811722,30506011840787713978833449515788875,91665826454468865793829873180272157241481165137916637019464788350645879473975010150310840902293146291992656931126968270324167033376486129121630187792978,28570043091119477607486271434810941955902136789992316093549777080231825016098719877969266521070065734735136676115532718502264071745139234043485122912585696279338999208436935272,180786690570103643547223396121772730987,108528628961250020844504315131020617947754912655980,28569952499436148632277559739008153387183897138223646311659035330310649418210866372539776314038982107422517837956714450026673215418575493019542990358066145959941716034803837557,129132440182,2332311860402012351147278536650144989743383467430469536884266564168321,29856945022911246148009197032614531,4599945386497735098097068380025635339358519991150576299618623348621917040691567387455814188432711394380671734840886930054,591098637510306989078023314150790033722191399588086928850662962116501623096965741017204174286405372518397622567938698,3114405128404368115794575498843794367600107594268675484302,190000548228998755598467623710208067548606455388684341054945939804644643687591866234382997,1140866482088837005447771726044165424415577708630925917242222018541217275329456410197160471190,877113390002290948326907131509970642595721003117718790441850219162,12132547385307178685761299984929150615064685212,39668018843008847386209237107743929928440592883025604701351865656663192503121093321482699834565711214993796912468000730360477,334985658515652789990601837771732265630,3990358459285423565637343867582352886834134523309880173246207859206825,13069553010992042246355860416995210182237063697913593572023,2582562669242337762428381159698091706457490161228272533988662228093613497619743288214138690601460443861446263458930731793,9345978221271752748628145979753803156812412589104545069435903343086935605596642505723380037167890,22561097320115064436916176420568630856986118840073082794128408697525570615944685870600901711922251183800053774585195822951192,30659625998725827927133706276691454470443865041830308265181322847863660248886255332169,750889215421916064246925444120739904614704930544603755392301560143892869297180898942892229934217961937433438061376429863372195944968885266670787594920504163,4953986537612599938696027515857526887160924301708968474014795568279253203489605234460197721148804793878218952848886004614806950273376455708463853426865352217858934516914236490745418519989049281219229580151557282987784335061980041280611162142125055]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 516733640396212622492434801724912693035410025776595999547478057132756213783728439498072224811999983017425050333419167885531438850782302997271746271706590381350685917212948959286854087117707797842018710662325984645100283933628532228924449861651082821367402475785795732766563247821280721270717357870030910405449513063531419571633695851658364738650414794586968900134754612416784808577497928200657911108888686036658545200491960926277301478635309647879734869242256789232496005762577635631041855852180282955045849773715074671010312781535311593361478636012022598547029768280780824905617651843237430229533361183086117381043370021144456784987300745929861922912774964107954072803479007105476729974887090863822380603745517767899820895400115943488935911349101882949769930487016527859165457897658442652681443611750932151105975470209515391021920812484444814181821710274818178445879105158697290156290770298806433923810377045585156579940962502465347935911072852788792078292435578621053103681619395126780717222153260852959201514949238207552478980017392849025048062384719591981717261282675592662856179003771710323998566129783940024861719563969061442155966887018040396490441511537175625180249963850622646327917035904708316101095249869542038369651150242751750354022555593912329537439280940724564611498456720219238760418420832243865550074524302456115865623980375466156019159115772353408857039756273436723772214303372461567827616046618826476469562824032360347590618711975154680742014273529395592260649808856379825563481226169780210404004627525717399938920081723139664411923699442277043086280171948712249796590716872393752919772489343104129986586122057139022646420911393467829149547367165812628642503859254246102903699660693773067400740527686170169363069476903208356405053514870774423103419781694043004032536980130310701609531093959395691270712137118419873178995983560373977340129484330812210962273990381907358787514323546982593525522465059274858421333833634467452053560795656278103731253336473177148623024240114240304023667827005246161721511263606504001815414170999328360140676864999670001487911280919696540023837172514141284483704891815045972236718324510198345564092316192713196051103242044034134377516908495286340431782781554930653677944629395812483594742705760038975752073406991207472281688031083061557006739932725984567964875283584410358107098967710349827297129010522418982003391711644397959788246348369735377633306452532987693400969270264596446589147834234357875112271231281627692722655258361284137033395113238293620021835115783284695119859883110549416076028737763339239295026540752239751964433397444274983866072521376565331117486756397275084967148903136390847012099940135316230144653693105601667644062775254957783772326064269728668998310218572870043471183376579586118525763889974475582973919904576625850503136602214478841003406059656670885084700215249669481735042457477323176)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [656331756252730276616214187910319543951881173892589753643504915695750955262503756240678033657269280044425066762578990,4660951425692861449394388435248150045708014309157085212589521301485341379557436216865012587107364639472725226,178640605980342364853529242498374337070048269428547349051785918367607518649380951678626442162390736669071756704409721963004129486891678543131,665273642015318793909666281959610525810014260690232841508544403343806264785961252410689407016705074507051,627197981431768697494107388618250685079728158595727797707408791644196189457177077754515686990709061168429,30506011845625926320794537317674286,75530330530726167151832826428577512783523104360283389867175232,40891873363218994328232229829520720,10275447243743106421209110289069392801928637709087880242409272723230827246166779017020475154206417921914285410,38182514079275920826564842880231744987329645034242354013665361972751828828583624523469946375868399447015250046336,38944762012252443229196140943814017,69453588510943375259495464042213200605586593225727787338193218766319416694849063307551205724931599747,4697654129344914986046899126626772254937559973730779667453728992565340490687905028791230060492053064796188039,38483182629838483195227502802673915234250179140004525854368430135354914271219712903873015635111608915470774807946,627197981431768697494107307082526464574837335912107903662229510850138274625636584118307930071080168959371,81320599337386894543849953790957657455738920288867812633524892607959747579042050169438584012136674373659885940108,18824324472458768444223765541563792,9321351819491303499392189658481031912090327976590826207273537329315427485435990699728281271681335335669837201,8478221253777267435850189320912245530866545853879738090667074895079890637445964014060704521891219,1140866482088837005447771726044165424415577711554553672659283290481719510427587511622398225812,414716968723058703203535762982033985777342300431310403530779635095,279013757420510032683361612714272900363025034570309187568351555335179715578409452968390044,38483182632078228504797234784861483362261607225932004651129145146864788967766528845394516753540879241091997609421,38182514079275920993438830061552845174440715828738612967001652781865326480696250134580862452480942417559163088348,1137860329527747009203148151670045742430836808285923446272772803049489412877892046947731893517553309429213,2562385147680690956769281996699996523719366776752618765277037883799170937198961689530016627624005855142220025931646479848,2528900873747464027699550093883604260192069531583595688418953965546551623610596465900391466204621374815090425222851711342365324193258,28272680760550260237964662098270874479873355747790918849303872844840840695,1419778842146258624579442500721610531221862050108164139849339874089390502160737635091580079256374660697205227673008685668412340415999]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 64531697957414804399633119156900801154299295609882048756366363506735157054743410105130041072832977246666349009892791570317271843411362628120727293324983870551779757351725287697348119217610610201923934838875230725113428016871716775244036522008542237764868042690967210780243856493354753642833904316226141304405689718188449333817663021113910256313811480235314787067100809332801585819874876855965021440995771311518609867771556762873981970852666314744779921279699828349672948612486691809081638795454154325925687769419303366039858901315223004717713344727709024391941819359040752383011603337553532014440891386334777350203878747050368946228601497809767983608196173163076526805101576113428474868189518917875833516654083456224077077966517428189984026896121037092684737208407234508589870800267326845078877024609946816560703814510334596106073702740990734089838311431817941546777043304837960007378239919738812107299526932890435022830459568303316311293992541413940684545109008975450326220077172478070663437842549911570959315797268842504620672631109732170074580130635233641250424900337347179815933994242958479258627455482205201503523681426966265266862121633197440101899686004888107640427618483472214700352874743670165342229838758538097182362859892491312466933523015026408250686408651244209995417111626812625202943849701988094734964960061266309076705672376414084327621326665271531156355811389121003626476274173724937674468695444393974033449765074881697067893221354603696387573614091036930006144421053428326249981762072516035044431378258406615353547027746330897163160813969929464448969379930229929933702848044019217833735156584028293977159097809415158525825701861509185759451457598373403441527945976285903585575683551559223353050151646853199324490377835604463155770565255729644967786586091795761573223120552501531302769101335875497074502837046748351792995652837401344353377157795945164338949220221924400492122958413637470181093223407210218011425636165407972356474447829231558157058329990842859568358930342552131083518180026258230637264897688884301482795998943853572621058926456073991947624757338279209485161337968250565049684223808628713706392402549889771399996487370827428575389826334298826813905977075963202879361286678522473161317069644484408156428735583010051425374287001729362588298847868072391270818435734082551487912697295154276097503654573049479194748122153065924643229444932447948291178926554308044163097331081895773731471042269575298492151572629849293914839024010466272620366504150832760244410274168737639406101926329376092021143715296154081790072259795845902634707477598774629302974874832618958206825652697683477220899302600542142302448810603002498044117566752737185223398068589867063631813223590613896947829462939331294015295679565334121414403809917315249938789532209980619542439256301658046029881917161477359393068505280756424834415649733777576)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4660951425692861404575617641438053196425577195808692194568695173820615857635386732409547497894464315505880582,72151925796941501508868752523511388163590348106029407503374551572705749575174349785938873829357252830372753944071,591068576128549266411956124665386988283075126524626169996892097229394641885318116075202074691776461140593077477551626,3733735970368301969457898139205,244591987909763624186083843461717601865,16815703892949183314858960153636462990597860944,1372160748021514107955959494020272506711660,44708509834827059551148380819336159624089080358008974936830095789029818822651216701674928324648492966272885781689397309189889,38483182627592176467170274126468401145706206438738978676642740729888900763370487762190407129927672272028434542460,38944762012251705233330202360164221,167499928754838755050949580065713991562,8403947892784703666672173547265339257928153195539958830331286488784412185104556822417097428733024218999009164,1372155427945475073750765505226260838133652,315254232085235109619025510840624513424386619232339982426271420450815668063256207047734142350748304019856559370776481,9024237776924909151973038054256591992318516038627437883333,1075147476746760331226419650594310338294326669956629935767829561575373804029115644681951492138495153123315,72151925796941501508868743570296587525891822265970716230729441327022696918758088596602130212417366489691297263605,37849973463319840771313481318133375779176302746470647044898219514944374376786796691431132077071516362201991541647659975684087,607226136796366375372270688935253240508198685787365104567428689913,3564948975666782234036142007612915402215733012974907008334252149641539185266503679]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1761805810923829905660203114052937222504081000692545809984533539614831928981710883190296275346542786245564293333765142241251590235091058928220382004472694350689902204277992787633647909699683529972848352427116586687680578674134279618419287328317493391041125516391387091155147080928283292695751415702502255252665962150616303767506943838737587809310781797218612401683756199842188482134475377290791727814608070096813014905518152916300739461389576537501514687539732014687103679093989291803366528272444463864447638133567443836711277645345440226788245706494928841633474294490685162261845253957041750650034625695709180165108220076752954395284067173720202014260893693899786180334948870319271761590600543320947445208399360232448149065093091541547687490671522437587666179495809146113504785681914409581035912649285972273098898787601997703325038831503872907194240694056528935908297428296174141256222071332988393725677434511868853227686706909938623204665066954623609298466167136055223635074293162494222185884877080512410916002816249230859183963841590607557880900381226914037980267628711659697793986219497653165823346595185833164920424536863999232754964798176189375673815787430135828086794570340786611669427288526152775010512179924905914475824611401777358883764072083508527648845126984483164122110996163042549914400138171204892699816278236152284782614640326874339342914521213201518794301321094384591333066579104246959038195654604447411487683402693401474233241831351005947164137399858747491369275344411210355611492111632416594580409497416609935931091331045655111546424936336589628752614647097259260749341965267982880756267058325668582835761323063610328287661822854078876811217951023085729445710404037805399001656418097880073738263817565100562651238041151248123773380486040119181738824362604637337883224563954223022098380912979455216089869972412857023780253347577148410901786168007720581327115265175638142995207032304128537097213162151274918371026109148082069229557829538735679703642246991085814101086180075637952149146152242968326841358220644458698014980396274075284023880934433940114058139148835013850708564121486082861775458936277631086413379207324796292457905088581365343659006220639696207416806010747069015738863150420176250191032981294369392511676848435378052861382359845697524628008118175707436664479455961625347867663069286494327228768736289419545735668887279373118166593485432518052069129537772757877781937298526164494125712311979518859695060446517506294314081827679888372725014454105763385682294312385642378066471054979166821237470459911911260998703848982577157917031794643717928004670235431377243653328049939472976169301300081572823552894936914367309896975822657458010015732026377679675824029569104732808659119863523073477244084867364014822152833724879002230131488190216045167391473730556199499590992412694411218741480641693585856899325024200697425703986276638624835439770453509115969662670256033)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38182514099434170919682273393979058477290229276462761330132912901849933729520742113616277231222179799401477812244,38944454997077333360948881503825941,591098637473604286793068283051438497861344084003509698641002827944930586953559004489002526935542342061678582005084185,39667958171306880431998095058104804106235173785953820817146273636167743832910542187076295350548022745367739939899270150336542,30506011848043777960028189687066663,7405904491031576252068854645875623870574072389060069175337,3853668944099917862119320812288132311774056827942499050905091251097420796742312136633980554614155359939806818140768284738,568963797081648120675734575370856102998409313162860048099610171249187087996510369584040502395144190931015,291120890849841525408581173294466281544,134470283181828375572433781619954354900143692099661,36347989615260735199092076455145551,40891873363218994148061854039781456,23192492332953397867265841787190046756668144215947497779185718476858167969711909056601,173312846961858253211081579910637961413845219054071284294249016847545201852822695458445887687312188238565141164055749855021215842,4697654129892361878027006199323897972975782297595890529544195922470825727388233957587137474887718876299243619,269067292692314299840253967751336483561015911554362233219542275797316525638158785457729730,1140866482088837005447771726044165424415577708630925911796374919810416944042558884228588744934,20122190605559227364356644617629928,67342073884717039171451763288785309302111995619495156025114015430945317816626082348851347920492141650425963196655,233349987627841313331163376,30506001937268728167673103746117873,254543569680883109042241676632551210925637199812657262891564216853534316287009771320820662865637788653379669757772651578005762316,38483182627592176467223243030217601925350502171073333226324849483926142841575136174013014024545500327194826748226,1419778842146036703859100510266197317015276997787926851476658976750430658346001586204646199145204454131439074470531921849347796480359,30505982130228099601588701602034071,22827930715380071672486236201952221775754244666750601587876062468018324907000812646821,23413177248166340721947993234007349318918806337844471074300520340792652203,1140866482088837005447771726044165424415577708630925900901356029667545659478415801059830247854,24544446794624601877144969796903207702550837364666651406640625223669814147094515100807760005887035375932162677286732088586678,54640135955365504594885038433585442032903308394628964872729016,340162675419709214986518228636939320081522535057914508952646365263978549522881,67342073884718406270002129249944988925940634556543778296301307939368075472813062524214761670572873495699152548290,37021696637398445754283041301358891374839391283431607413982351479349788424364147877610436060249286747742710308722366574866889,551666269263601984892900000232072146116290790502344991964243109312222335948942120042913330066778462546116540278878698,38483182627592176467223243030521292159967375983300370757353373676273691056483107442831720907724376416730153595381,2085219568735092794104017171302557726727925063514000040498183482002371097801218542196732524906424570671291578230940408336686289891837,8478221253777267435850189320912250467982819584094985908902858351759341561599387037468841880957439]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 316222840053532625357821739129274012261024015061366129910137057739519599106922173960968477654933764292445587303947413334452513039861363726398392317252177188903024146970867806377467920111502207869946743775794016781811714480377950354395971366548086087768197259734572089824743339316378164932309495336548016551306665208762489959488612270690195134986681121352563136622800624092401374437186542321204458490227988166148511304145854917701607905850329551877650009385271016838406006833769789081653019656777163082303734751006913814019562731692009684334650751478818833520653913553128593204400388497952603351167557383480166946558388793744835379097441392462518210910019324982082427721063377609430112579079741521196437117808717860457726018953677658229068862428010123907568244100738918161123700509187418017364321200058736280266171350261790600059093467621814967956722808790791011942743837602832653937945638747824127441498543058905542643401955095159793495746789667665593184810903965856118241688179748043416982796017434888684131132054945566443176728644667101399860479699552506403685276703756494528908951955476216886180469925026843798647669313784452245804266841449828064520723577584084992417477184182975634924968361956093082935042769674723476569527045530146205632925225271541493296369094273817769666207043348405441753047303916526726922138563189659313410491723621705916925951415196687089097784385594970807013402210461335616799524163553376755479402861093953361082444978464364411483057576741211346841116052515629702695806168277267346006692819463770946275452113036300809067746800958983854643688644934871897668983547371617484928853658431234228494110964880310911433208363229632738923501926348009356322615678645241985760944645807051705264805481341545055740730169829622945748724509934968236944923545232100671928569306954886904243532320219691164920405782102111856729791159068205669482105841019513531639364458168637015947195906555155250608738086926486350742242700029434108116328529562602168100838951441265378846925120599468658588100749772711222152138861421987705611356091639269547794139450074311207145477859575777321654508458465394932195325356420214351307169193745822442253353755789500154925268983997302846385546155361095224438360288122182213019165049488637132694882098834747727980891080920701357091309796500414993615689696834126083037693190294631602297538681543159115377512518577370998327246103795076526687043923537986958042543369852431052478534484221522524817735684758950714866676508577782109807540644325278862996234655922487470435455039109706149515081335652098000767895625445076971655506446338035406565299191764956878918746877863352310527198971242518365616622714071584811189825388957019314507782596131745723168100056173513015606650513471015244758690648132994365084405267220694527384794710230205650240768660119913264215380776369922172776242379111399473362639598821323808284220017568560821947364549267130288484)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [285802113053397515004530094914728833703,74124259742005761284211008263568474283419409263350233081950920,568963797081648120675734575370856103079294091285240746407311422585524396684007167065145153790582685020874,1101580559825538052689377539030666222915945108418605772,69453588510943374530942736506642948041237172200070255232905362283585579861555928991623226177504785102,5239115798283600255754321834703,244595152748048361155839798322220511952,8477339848496753085966149668821641830763319403857220139425104171788487694307995210504694203207521832511058643,24461895515998590900918665731900923684740196350417341582611506527425765611597920239157375953077060506310774573316849528845073,30505982130228099601588705628566332,4660951431707867745105478472616812555095078037268084057833712314504047538222791211833270006118159113949131617,137754647731703120414361460949313363609608433808288,8220468003505497945739328864694716723506015387769593143250054549806316482725238979485604535727453790403670962,39025792611836539325793686252106713,551666269263601984892933375029508410336328212606075949664773383557818872252063614604190962314895643153929787569976282,37930559479656249832412,4660951425692861453468460387917122218244973090783241393710437179279036555382322802395617109511493799496496099,38182514079275921026813627497817072627080542724702681081575993158057165501496984300507890319515936728737044870118,36348544258338844324355649970385900,11539956796274453155683516050434676441531037323287519690905916482668484582090842379738626086662193929957843528646164917087312363892356095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 98965246899922371200873413447863377366450907743945580299873788139524312457351088673265062059738343019512582784156284911494020696600930759732892355577079666642457960400885725785953535114694400472763112977896896016371647408190131639097573155096414891793146780653296456916700457777530685880674443960751499768884558848839433566615275700079448130822604045371233664407030024713634623704073413823706060066407829976379614521456826768870924916539238940296599107768655502679632200347551205880484006977166224420244702875547169740683744288895973855734710687110705405110459160138160542165036929852605372755694432948106191333510670149670818675584585950620517333892140451009016648750334797908797087033809120437447216138521201645402411372986955563041193954749342832922967566744992993947993811380148996593141593073844791038271729160445069421788820502454529728161704136664477920475493472320368592218744420014797910391218105706739603737142710359723201560361108311600885136818280213193289149174352253642590085759632114293144217869887954551263422247259253201494242980182884503893789085120598950566402255736291670150967596298618817433301852291645658778531408202171919272697543503790034744180509744811687616466911353917421742623028854224568776325505959667345506122145699198201275756706182082830938586723497395319394874212889331742260844246314518678721204729593957681941359703764025868533813663334106890018737296740508692518920542388977981462814200207268937110871036278406384802785243012734039446137970006029026061772457561808938274970570922317132680788600435011208884985157339851290321529102724939129395211997750256520584079071080111499340610200717777025274018549124266951527711206633944517148459330477358614040251524904439881920007572088505332911754170954221701805550559259318887039630850992057095214246584551071156942487546646947605020402162291680876826695906976314914940943596042094825236414970120845009166472261560596431270591296422035050300023229619210878028652668338842383843949345742253897936990364888771558498859967495023832478505008870070664230379006505158280363620370992192509647980863300493873912551966159386707803991752506407855557065361254115440425401756650149644301150444746545622294134404372000994961836432043817051672977839049932294520999085405619497925462547458182752385827607896633064930441606467621237117565141482836000680551217876145592442117299109149313253094351587200421756046699625470939086258218026884777687218805525009802129805668260269677274864050918523141052067498955549921400196783910873228522397117839518777662359307186563801174494924849222739790968428840760105985904384295203123907997379150891559434876897437220929117310444909122434918856966378896897173802207388509414567414028370472868941476539775537742481687053168527492427632033645441648078423289325147182067932947068867438990745250189391452602827823824567854948958496516332352521946741040361232163191870341679940329)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [30506001942105612037756732144661514,37970849813664483375029323817432076,72151889094243864628509955381298453917877347161771871719642498354261649029456491860237526199784946233384024257552,8807608129509460723037408111500453518961457499303358381172521406098229360012456681504449729127065928270459970,69453588510943374105924630782575207885548011860700689465284444732566783202696601282427058152366257222,7538454632042734230404010680856951630183016440225545192892468351232435736797647482933761298216696014415673069793736824287004110249590750904052174423605607773278,33270087324466273981354876977041666781778607839170891844273594556547151809401465386079,8000292136371018452175635569889973068967247071907411358872207162301517894865723474067739393789028586847777891,7258778930602414096108858056391588221814516252160412464228,68544527687098608815895285277511389403098461433267717172276162468662324504292944686440855842845349544685456372839,140913745711578420824692271570599326865,1372133491951551531699563201354615676220621,46408252841306608067134711225609735357974847698129,4660951431707867745105479079700841375635345294792530081162394739973353087071300540570084756065589987037525227,167499928071442651478546424434592331008,59460950088142475020070279242459050425899614855715773988582658,44645758364796729863468352662183567335955761271376242012672575278469460357927290165323287244023107166398031443229,568963797782527026917431875159003518114951059279922717509069745979170913576422033169274890590355674215737,20991079307324637829163126904126426624525950722503365009408392567169193425860117268511563730367669391934849608306075931620739,14274088619341188988257275404322167112843441579,69453588510943374105835696125661068881733272117675774489433172658641284847295951950072355436053509563,1307903432148264864521784272493734433621798116911532684348538436667379730937435536334820324805,26527433135319482435013157728205236375078527558666610653195973176214335111639456119068916017455376275149670875482471656437201,20991079307324637737418697853324500735242056638201784317442241691209601417520214405269694248430932339545389285687565987460574,1154352777122041941300697570309846831478239,9188849019100974171748564404140809738458281447,38182514128550852567948903888965630652959281822093543296998218431704738668865190059885762762120684856629826532855,174182904073144697922600757860148355218945934790079097686603162986000478008991145822958636955595498649657794417011626574692801153510718682623]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 26521501622530254834064841325333489724121341358908496710932976496856922801699257691388772176776438563324083236292715633381836618117107575563233217656616818618315460513238783629543430057334634015395258153159802265363417986464409576734778693373859544868518209882191888247914649845050048756298845281184084215418157257006510793594064393213248587130067743089448489267276702882429993678225989974483740303440437606985038131635823522484996254077396432226739183738721352149681538859396478982168161495871543843969532888722672582347888271347918131514161993087581325023572736180036188540584313295252043880398258777017773012791831223669918660446297394514765056327404627341611393582886505752667731264466419110166633824111539256298494456303123992584916462420731134781768667187161183789403706391819009590567310643132497093966358926726639620032243615882704498090150415338591526190623109605392200054899659219607738077613733805216831965975489416612165323315986382311336222523964507345378271361500646100311487588873199750036574760893473419949484035918677720451308484480737020350408551521763508922280024730256388681977275345407747344381554223248441551623849093407446920542853482814192941066151128178305613623494102581052224323648053591041926606210988265913778165098027759523477117211476090351304861915005742664073578559559548363502355719638607398389254442561070166533512601991049535781878660627001779744936095435880666484638664919047528662483434940035757021094482565309322563879848267254548013228049512569134423879952769361562259146532404249281644120795421855723579479855476673821486913555192523508474796230330903711538494374390691094763154651579721785521121269179617368835001578492970139739707032543673451289059892727478411964684952916335155866330745934403271401278903587335872213766869870621750001064807538949202760586522832168386746442208952795402892688307663552627932229279523701989881504858337164975231346270684390902376580172099637452553634733543201520311007078969827895854375033061850618125050851922124454409618364722326543705315841332464935479981012790545070940608670094670067053716094807537867261810006469459415972082045273171818043018775224208495504827028951951667979073203998267491375090196151540971394653259755718743013564689546864018646662749755203348164871782369575237118191055615473514326949153289635052914943034808624975366620789407128038874666354991269903408310609041763439654927161152430070456210247800833111911174338655560390733506106093786502389800031812762270986207997018678305378289135836496099741168472103913768162086492171748257335602559884654355182214693952620546923416262880601261982249699293730704693811246499109006461664096522613069608113285050410302464311208609233638762850616397426269259483838756175682775152258541756093612808131535893279077907469866846895899617494093727969050187385249099676526605224853695782327954948150769852772815823768559440844296148)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [568963797081648120675006015246197201001396575109898933078201054216601603493033557407908404113515628049986,38182514079275921026813627000493828802075625224131845705355250645611652173870712322581373314253814243297109063289,1531977389545058343964404633729616961840834205756721704905313227193487145181695782432844920497,12549958775154514343371661339213623829697721879433852913341490831642163566963972625308037568116410,568963797782527026917431875159003518114951059279922717509069745979184206181146023994287731499094323083014,69453588600573953168175802822423597807218809348233492391741197403523630030689570113254819351157126921,4660955911744899055984687064985505737099101471491298476592622731825071301320899388609817413813764662751246095,312791155741088584236637420652935405004246498169042092571140349270426994228526789404112030605961481674198944611153731,38182514128550852567948903888965630652959281822093543296998218431704738668865190059875859241806401814430633539447,568963797081648120675006015246197201001396575109898933078201321841890832077440292907782497959317222832099,2562385147830997682066807156329444714285333875780618142180060686216444627399329816428188764628951929768418732116606564351]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 299218383067933963443782164662905375846107508330138776765341007941587730327398681562787618976378148822186630171894914826931607301853168051637501370109212167832734214958791678819690532606246367904990575066786106094570393019132729637865801228526217182398620551787985439596831777090397192501819090216134511433989759664200887656982265432661044622690572138615838212169951103239443625045254174520964252417412319222033234307242793757848171076852595377853440668161551355646847791542213385939173757657680808044004300717647164182196676504209777974469804974276725777110385872374171951083978670319273484341906936545506294062357650403417480557728240782751512600397836742019859872686131405698234779660101207680467309532947370420225054763327368930282088613510872971893589409493962639699454687531412751373288683718279822709636363506604981967278032770983003678312213426162970118210888900036707643775781073983851174256838581213106348902078749892822895983078105699227395134167645948391907724029565899104951736242949812366845593330520737824496967580626825881208467827469154529415365441560133634676306394189200107189723342434910805525928843627967902131947752985677847517807336488776505183271626484683816288532192397113743300458243946813990753470017574216214961701218383227533675592941753312359949900110720542642406330180504096800770427782757702316918079077855465498805731454412047145144268985638379135388948386355784265465134845886996110478987548254634737473539739140208984623189924713207477766424387986209100720479688592404229542395334492091568534968994500789111192758048322199484439056572249013446348108017764477243823342852392311480753485722373294818771040513359986101475099942552055433872845260374600897914629600013744122996874285999701872715310815426955652057539590741285163509867764457325925401010257052136444965336867673970439145655174922182938803632221855102901785460490236332634982776128905255841965080718302770049482373017400680685236276797423544634930674140639923869021090314547182823209582183137574679429050564279542424882084899358965772908853109401800910465894879228864700757838642416889402601671244587369135477136141345272143226943282000697880167356161221021200020405672109230759531187488076903291818054579213891495666810806015952588569324885500924062048807459341322825132741499485277648589931208786093451216512436666685780372984993917091392322885474133352849978442624549215804983466387149645680911479013070885739339188080029600618582691846867890208415682665235738028169363529194241723706538878240198324755397464820478683523093280835206004954579214796126286829516759542215544660769286971393439212766894736882540430215008014846029608178139315303842072084503797549453612338137136264291647563409251272270119287767023090952834656552682530463372186922005292517049361244319613959440504)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [69453588510943374105835695220483056762865792860095084604272589626050000426393279483582807873847146503,86383268001267674336054996286085846326721170405114363755575308,30506001937269171051664865461286926,312791155337428346418855854189348195605701168448374102601744875024576103271841597385416293611732181204367145811884056,11240697265729331804156592528905054631750055964,1372155427945475073749584751519938380347425,46408252841306608229047321319541738675790741583907,47371563053654512613412,2941594590952405942802891421735,16714428880702844391774112766703657,3179279078495198955583523272748,568963797815901824353999785431947784098196216080557309506907510182253874561721640428251566353103599024174,213357807742454971205278007102643157044,131516928048843310453039295989537641017399071583569124068428543295442836430124649396491682788549965879,591068275460016622355105267477270414668820890599951066322720257408730998895360065766940668858805154505115914106681401,285800165773683075890510620397005125694,212690516020836410021160769756261562431,65538393181146735252481535032894057759018264247215690519318112086163873851769327271410918135068647931162522662976,69453588510943374530942749172286199326344068860239224145527270689546944855307308909845427087709681730,250569781907624042811965614090527258691,6154885262410789754812506545413178521960051613177848870982,568963797782527026917431875159003518114951059279922717509070058265842229642153921654129937061145542244424,21156353388898712330004989787771907644878733655264718774764156434280896589761841384788894193574701126068921069607584717191248,140912285378089370295122160470866704466,5199499298584370930953417963603,29857747258833801269723975709636705,39665920515025673063962640556848372954607522776905089934677897232983027074679787852820426226957167900195418042561711229220965,8807603649746569937200532354362685878582822508838347419995169785843275769060708616256600341068847024930142310,72153999119690356533515247212720153982342367026589316824370388704986466034550943129933302702511638143628671563880,760339657780783627020976555209252712450159829667199094,16714607144068501486533702535624824,2562385144524213020582501317221468283208027446120663733416001567557984556402465248283902798003584899069459735269515311229,348932653486757012514218377358037039231,4842031312568291033950720724318519200696514405690417228387375109366717711273857144034127598904045497672573027134119983242,146526869075358584952716503862397557333749566584977,60127351070435823495375278895448465954013788401307248934270485760030991521028417718737448403418305706499577591954,591068275459996464105312539515992452260319016267187101619816146865147833563113261206796644706760587168926606955755668,312791306084509859617437945508249884554216293075167287615333290165774104342175248243628440689568505319010335644039318,136924845225330047798064499586089629848,16815458853089688723569809985718076696085149853,774433390253071059735745154120282020322651261939591469335697661196535847927731334924861841018428539440021355177075835818446487164573061327468706,15578613941691196005921510479280292,96622201537229193165588307948439567358584792442750995314325677,20122190606767415188096556566329519,40891804031323239267055699486226609,84176427118042336472876327123745446111133832283654304337363023338969206306268733902690541964087122748116041840818,2562386379444304769986051649603583054268139872871770420144810313038021462771322766290359624492467499932312641278633425082,7847281165733071547641704979845629449909082296541029808319,1101591521132577415210826726435087287651964637688576195,50623649158974801655411017821867839179282077787405655390828750,92083792006329777795890724974244057132589596850390,2562385144524212986984963086167016465685238568786139199755045778173950928255616657338852573977211930953297789383686076631,26043871829302539854562700788283609,8403947893332317351157027391159356226131931783799473950656849198097316718441742521916100146283570615648631002,25962722379003040868005932969015515,117291216078109980071141112796688797679600255416553,1154320875163365297010624036938659954211053,8478221256761206765362491242151426501906534685856982588101607094994080659025860283973898128701701,30506011848043778176238358954293560,117294962608751839419677506006768442099928513952100,4697654129892361878024519461547168531976238709621513154444070536791930940023051145206356762687316880055712101,14273827283148413413031457953532224187858434410,568964344695422248045005745223916899174053178659803832367430155178689695808773997192887103135516211657067,1393964742453248214738399575522564147427693,47375868976516587862382,9926830974349724834866612465639941954820850936607212616818608187450233508164496434474592465548694071520901488,1307903432148264876285341979307317769538696785929380601682906909123098481323554278144810793331,1154353445468141885176594178883287623154036,1254326509208170934352195061289503993824028626971116651326527334351668104631151287841073826397019418245493,8478221252781467414429439078272495275076420714828676739933713574032190504859690064508384406780285,39665940690084158274877346862959086488261052826625265530681762397280091003872048747197696898340697129215489501069325203782056,3464734948986364455119384158689510258072724850856734083650503297219021,3723874771756359772853804775910,1075146929833856964441678152607392428012156696337747004612311518736748765278591957773888690189189819513341,134469391331708797563124535403419594953789661002239]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1113657643840767506246652667726486713021316787822839945646336389397987060917963143064725228792632138228192653219805736139533365242722547156297177817029835626658881239960070008877529825113797865306309133799256186863095133163955196214778226231800350935330944953852019464959693611542874397239250580034072996333138919027639081623731398434073035768718103112920407067377128101305099301723085627888169891034794813876048798959667346639359996735699455633894665042898626554226867423259372612807935757855877044220253236562841026043267243014130804372419634220837791198511982321170646380372091640026070998935983338382382287416648816682168615262617941226443464693304742660667465254389390590662350396229611268678298562999352415298709539421291729945999428425872770507224580268085538334277248914060362581031443505411617027909733579904516608549640279501291608100065523902606618833920579738823627034137467752317589244488159727511819705199428977932125194827339751161324705457568560574043846837895953315369655238979413835124785405989161220090657866605217450324101768718637062259426493289785640847363635123946349815994252235241054135992655975272291760941450769956543418206378506896595092681896566215006924251386663511185987566549677056819798913762847793939538933260407164043341503526634484628305273591517267812249002254010149710848156681558543456870866401966065099684073240266992710888990635051548748912519214869560996317554405636779716014461471336422537967806945236259777242465071424688472932430125330118473551540091079173712605739743908711717049524463370127024941976014137501478430542422219284854605662087028197667341079427630945587250438669015121390811932715273803416142759439001615518959134072415533188791378158059506756408220366304124104290202541006176098629944018580398949390707303378125066159719156021019700562929922870553492152689116763899382404160419203577276154059441912254936905300587523079453030119188789545439719622421168808090436288172746979435339747833474308470976277329905296548693002544360083879166989625981279057595176710115588490386572509342519690101441023754239435902713107944571351097621845241428707063895088229385799956743912295412870813802831248804876223214185463042977701496513099819672659322892141027632358956432671967947897327189417463859685058087044898127261999776301323567177317869989845924839442264456686985236538025699846781148514301933365987599512636669175709193297313271988310290628371663580528779116941717994156673425824021331036662872800736996470719127538791872351673061557500692558852687546750335941478077310879906855891492266530088104490729025490009227671848257798144690373470365206189804401710958398514946235269700712699983434516737583103913619351486597096580994539234784303928273085399027523241824235315674254944783791154362054934118327776053559442382018476760000327271091803461061532190021879890272296058875620371464370228688763914065820023344505264986472594969833495208453795058171386952824635321444876407481711643388364282523076815093126636451720099188336476953158942560543901700597644469654224493782414658160091941314058250001821855650175444597312794699616442979030259993728)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11240697265729088385530793521557145443867048448,1075146929833856964441678152607392428012156696337746965699830246341042494691156175593058358025928015198728,2562385147680690956766000653284166511826277215888081024850181194472616400770613880023746160995354763243981548788885076491,3228125138763973165413036777807148982554964576773882765617958806856225478084426005899366627129050490301610541455625009802,388071239078751689385294476,4842033775645038854153483372885660194227550263640080655658392334743126437523902281180489897129754943734258240984539314931,39665940690084158274877346862758756218225524597322845204781030093070383625563791227059370120654129983569784998114798289926946,324943386133169423836224849274895050772869034943454492921750644338239300967862979814692904211990269368504131517251589750021798691,4842033775645038851913738630707855983670107983071636377536746837508479895779266433905874507096131401301005003062780214055,3114405128405215587671587239875708555851561073518678981421,171958921685582500029142136007608278261424125277525950267615958712350942500960629456934493851816738448090518658952293476944952128,8807608129509460633406829049041773913568522466511156700622223375933508997295328463136878092682740037201279929,304411954229588241242359682841695075258,38182514099435811424483603669234699067385961526106450932008335076732165435882385664529222443399986451501218380731,45676966701299251781500068820847607351629996112828,1140866482088837005447771726044165424415577708630925917240892790555335879770835645335267818431,4697654129892361788393940399288595750072324974144694162423881841637533412584042814731465608671591835262630850,38483182627593816972036789553027453693444582983878001765127300391940623586693361689188795904121373796360698051533,72151925796941501709125688268030608992024716456027677360038332172372984024779125900029512916801310329041659739105,11988294964886315158465439118769301878645993606225739577572122785871461533962247132629049049536435133950239990586309699009179615017781379064743967743]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 28336075286360479387588154876511346343462818955121220723030508988381735379156215253144825874684757156454844346146504869222949978607287951167898843975334430759054891969709292321011142153776731374214001650049126812974262199052036684771493024233363791510090027395831149385923872133482751271239758102119866837656647025864096075600624904309529005909895242968627363819680251523944688368786485503507707506938254116728157755925757292143655879709743618177188039628066620850564025126336233741565055554603624231500972983136099439135491285275035271019475612798451782788313152654664918276149451546534559833438327816830650418985038319182135450270920416034246488283784538713500323738022202361204411062736549684769142869235025656051441483039757515835586675148835598348413860958240387117575700545687979575102795873264469928973471290189791754672536272841649123077963016470438618909233198668361014097461905264971328850266726976552674661921574776584210246299146428503602649184730176075937680253579139815350090034087716336670851165368131475678654466663140569819076109146850878759629426818678585741265796800736518789632774267741753108569415200828661731429690002558847828818509510931204976350226287708360033170129788849205013918148282659261693094593182504562603510064425113398363528189636123799891843657200573593965364131066333376514936949790609824772798427988133159645745453227618198555417899510339307307802755394021404102899402444460078229646544516605215859036136662434690748869708722079565318353961053395466725947069687790967589580044975771104216921686339634321888385675730839576117482684706665246352608462504155884464025806684219969469396694946376051945045616668266876772913873234143291086814041843773416201888967738533482746601681452760543416570639976518149294440252225211780949036630356745061767283864779172758721817103059258750013247036439890204966966205746714538158349892383490943500385194203057564150663036275824275982414649965399550488091348000749223499739303305628344798860494117661611715361453589577622472431769887916840779459417777134873463907803211101688599104090387538772241662176309839464805425499304635834125218756924811279969150637204111335920876610581076694085126631136697287399656713840265035330468274807239649085656464345207785193113874190624185514292245820542149445403587935369905736006776579518672366113356082200685319803239209869884260403175998249424781282567579567456558595419912119260145877578866731523819065319194702216521249863694571473201796399202069684098436325659265988658878340458236433113430890198176081731475919964792503366741971498991695229214593592723441784727351198796296886025286752468037096662082896192125303404144080764391162050452570425211319293546927509957433504967910696196834000921326941951188759174236578182320078962368607604480062795853043555864148587282948528994496131739091903231097637404332006252)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [315254232121984841896125724679964068942581646853679796867698196874495388493622177849857540190241933691595804744203282,312791155447520761389541062909533481076089838350561793276702928107384856048296055220863837459074925533088055103175798,1034939117771138149926015262012655626545668980771353504467792491287980763414575580441737280679,5198742751882744576767244049330390646361736141205029043390,312791155429172772461620490816646913958140019741594507408265988758967117025308655903585713208009794306677569526807762,10739937010570987599338679529498535208740786560912438487645296557550181388153694334895017085934144712482131943923068119988898502549298373777711807725,1206051633331540560208361988073265525593756602889078597639503286992199060206214697837077314860,575683852328206625487368501801310662614910536704570243790256577095378310528934992024505749215644469017910,754338366459584160902660193446397482608184773153963330,56522081434836003504681347861374052390847779423727241561986348645093817537967973019353081128909065901047673896275,38182514079275920626279385646707862807517705935482939597168779582507225343980266309518370871996189614345210150253,131243521708234492729697040113207083497577721720916377648905059367803038902729025340949506594961472888,304686055790143162203979129,1075146929833856964441678130368073736636037482587872570144300292388570164249676477897503530389257918201242,1075146929833856964441678130368073736636037482587553799097716826762801511975946903600370645394785799617947,69453588596498885111884110843757735196644150632112521572970642659267993292781204605646813090044558748,92082855413143063387919312163906633545132708511135,1774680562993712833535028717244599348901507651332673133761125432538717336376935658226158785525280081613094676258276733276359311343030,39665940690084459236939731544537027002740132623624988076859029013352936267313229721526626507928731873726487375242143666912767]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 15684226501298540826765263887146323718899994323006308285876655810432363679169624364453488561296698535134575161944072150666965817171759907895847940705074060714857731028579979208409779331244024657283073873879111835782550491710088305635509941966869371199967462736661162786164073098225385316120882929491908112315719733034274297132783939024258060004213390262611430109161368991452446407828990029655940271773938197128725242405825021370587233591998305278392983904270477730259839697641632320659098656901303634800760169851266112862931573424510174467180266914127382785011579351805501894928152509758682078842783245452048831220299147371538619836351346805756685326372090932417887150871376103080149006286799139946840987786993731379108100674143637684355783373782218201629100531531473104744003174912389944615417393863018316839889600683480298940205509323300800066414203768960086773494591250150592077151921486918966109561234344826289861331860732149544837138789564744272639087378263755609170668065153835873397868709918191982556941860621670422391538011063421377639293819172164510312991920532540651726548241071953372279690863972475136147057100239595244450581586670864705126580367126519169431093282740771585905914053015997085267640069452783224906692154497545830508782962244509906527756616293138713535601641880409884532141233893827640958136120748314078088286655051922549891982737218709895762568520157438004943345607472653786692734269532861590540782694611002617774360599134818941023689293189637323052751548440619586731270939022749291189582131843182396604750173441974184149794651979532277125272914518433602122513973562570181368036127619053566793698839290557518004619135026363732166133624592883641104899168345392114554981952418358999646047072955473093975774645486685915950892356972086994410232175593731806015692266448903270143357093252648953504675604588523844336765427778946250950857028767904806932489588703631273785734861927119730543559494820245474147100829639205917714545677390466144994663690002862948524304568153495086129421288415939099861128926156574635691545364396922308484946409667590319047189308637866626224881926363925712062519112016288147294333759393173676042742708141739477866120403515916679692018946467532431208959849391956598366111529714865588678634439405733367941864611586414466784381476577250473767481841379273394642138720401156548032819712725994070922163746418482870888096156797546047120935829039195273276543869964369572893703121311829413857042496414134740585681866481815818216899243607967890581698791153309906797621369915733446158364082023620573145264747271177898962962829632249802392189810334171358960386781531299845728311836009906839117005658722796434713159074281684051678410510699446284149789932579257739734928263797483689004449891149474131956808217489356659051879780566511646536866686045412)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [312791155520912717101790824704216758852982854737598659417980438635137764078380094748668948430731168770235460449582749,1034939117892732830432589280910538697952686472565268661410485210737791795605042181824323895005,568963797081648126146775843101565598975343908254595168931654253230250247700948728627499268334814685675255,69453588535388801925472238110067175992610141896962139292203277956888798430574651892711713432410373979,3179286331607538891971055370077,187011507859534868733507297531304947379652676327568959784026036695209997145483804099592096,186372110410447074127677178508430219666716748036779765843699177702562006679462,2858093355611920899866050217273974586778703485674932865734984717156278,38182514092714936693104036519378702442087325408587546436412379166201220153496215546812564207083177300140199362552,22828227205551998456957100000775013853602114876558979484449687070611068488135932723199]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3698578448015983078981311669350828072676294626216852990736161461119080411363620329642060508588043307031053099358234114702012383541323293436894776499421198532440843953476299614113195631194670491411431232744591988411098873570408366752242119378618358317037815670930972491178541283353894444153265070748896464429496163243969447133294048934133062222632205594359504553164881818032011459781063014716306806773566118042915643268631895658629910211217043012266303446614147377608101650696589346999558017682483671590869839899224399979642848054652173459082371687067367755845687919942386837923868215597064119776489106175857576016794127358309108745745304595850167046008999195084306506676948153873032678892374919134336397618446540475001766202187543339865965471087859945481178732582978719415899696821252943644642461366796954068099320189358401478572662157227126671506675998596265342383737710312390510075854698397604163118909349111430879323436509468010125104350255779588912617272693467738681791577001154687744399335817836300787940505715820040856390438808030319230048713400374414967274496049926957367866308078849338439830406659280011331235334822864600444231874324451988378833302080256258831911721906076521766737716776778483192522006355988871122346741136080633084112134422522862609997708976658906285188530827484850394385360357888480865212023217930506896639471497755917016573707347877847927515921940815665314963017486409564069243706996670630352246682739437134814549052611756775592094451720181956119683176052616442682193633290628147409926240082952436662634260014438301245717768894484444059302449846102236210705120017968513523393703543355030161852168540428314905610635242243330060176946611455884230566014457852043747539898977244309952297482498725797004935562215433921121969070510379642834304599139488613936478982430666791088108633800892341168098686989029663941867151898401378869117570448253665239884215290939294806335922489642666827340644455325048642902906138820193239705355332922782285650467364287635536276405517247825067093204673805912271779475517537289425618175860733108509117608091299553884154235454028847799753539392943661122859225754770663200417796172252672531050440100480357849888000323574903937773055976672196389472672380417411754850788237400340752531860985343687789412060481460541784927840216649953462104463223727852793869758101975753324315665344892800005253128802233905151430907174336927108504486081668273637169775259220836798873367690961538635191359566466735928273167697554501014139267197970291798571553322241064495862670738161955934824351794827156787829919020487341478495152818635845349380856038095589495419505852854432494996113339318904061242783042551655138488058881991719327817289644616154206049332197483300451702490864822862403940053737087013257048804200820478559971804024302220154554066147243421111808071010408695658286690661697188829313)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [29202624329556530894773044643892128592401042162067909237865890705369032658414048952434,90622290368998873660742459086724252203183377957040,17201523623840541539299230637113684,568963797081648126644463478149756346988538294596314883775702167126723558808792730484497172327279477506479,146525977127231042538583808618966706179886974878138,4660951425145481351823945491862937853682739487268646650783972652760471757282972985674118297768945824305791451,8478221256761328360042997816170309569410417673119029871672076683134341394165082368142910028890607,1034939117771234516990749478887343256814200389130536674116244737640470071480198272263053754869,1034939117892732830432589280910537492675530634636900914518032860954543658727771160804296081910,618190826857947967273047331880299001897724523250743698635036877135690283437140432013659303190516225152218928623436287]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3224000555317347966572935367046216753132499028319544609825108290574754850044675066987972061719326424891156843437969672290899637177266335891370781623154634322930898519329198419391989599045216165994185853170002438315640618792101791551522145791809386394324115486340192921573122347651291174446350246560867219476175746347049362112414987879428061977205602104260370099182577209595274176168214285153152021226501228586287103433087659131738787907683187222207349056267019146570377561231726438433053542611940622967621911855537811834205715337409805109789425001600913007796170617879694126644899644240001305558041314105822331673741538969462111939323523136657942262515540641077754131734730529484818766596164902768375665511292698893462000488666857322486711740192338762624718705521532932902173504400092820617369989302835084777034848344640336105283955581109684870663389798301362728851613399258677731739987166672552136966617473125920050110726688283493624835555177225724021691408593924553300403905400174127265576243496149755986134557824315426091433524090109336428194324325148366538778149849072740241787257039656589312541353938611546103671555846688513109355829508100821898129188626014564993087644035418377773110310912848598285418791249731326327573352712062514783485613808822501637536550917623454088570309459984550543237361442622820576955685412031437577468457632886659862879907550314507816892615084081567262669093483045339533893961922935510001795727257421191916968761328874797233467073812811640218978694070640159711174526510921988816448287743241202872588272038043127167207237213877752606540444124726556913495254556725421920907393128646887467589859987492635381008965496923901512876293091912113229341506675772065944825122217591134936427097563372414888236556776256745725432815288873662658244478487191001659445425661464731025034705335901826866145782694872733103326292964616657446326544979819611159756134706613140697890219879453556822287842007596978501334921293700991132612180960847622413442885143644459775609283874603715877825880017570883123256251231360916450225408873609857113069066964395889262558911274489056595448299935549258419812177712460657634025377869970434808581521241463851878967259661746120485269335112636117311203852230159765451689876817605114674336003518232049765470169080701489897580055457794874586890553174596592580175921556611536192077138161360321053296349609126894995303868498731301463724435578299864667086253093819206113034885361100394340022322552668386938676673432547370902485862121286490528773929166368474508269459952981897841077303990624903463422523893421377068956803319382131986592141898860629641269760546217341892283644689928887696981903855832119694213890923839022045248312536064042186072946182089230719976815892167000584172963979189019931864809741712484133769533105545641488154947752134792282900332)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [16815676627818772847297947292145712084952400411,8807603649198956252706227243975260049859810954981309414088416154344071332645586737170524918219872594682823279,134471353617613855210247835032715813140851075597255,60127351070435276115342901065114136861690133746753592217604360758061096816383863508249301509323782306688269829068,164840985609104661655972453867487511503,20717121950138849262476178719638325703518890280892976005423442266037412480331112558077466305711887115053838482752336239311142335660803028,312791155429172772461987723604802212767848548821004604775791072648288888450010803151042712378426522778674821412799487]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 23526668484488792811840219739794479087173777887666199657277165389764965250190923226249909033321864036776505058073608214131423632853778589788963327637676382181115410294526241585813822060380486174098402092429602457452916296297807275248685990503682365652888782935542080388380177192166576722907229319354508525353175999318905452217632481974608583029317938208627250387820924918590076776363545339282770565361007159687904158793107619881487943428743113206272341493238566112299383679832406579488393483893745771802781824234794076372779312403106709388334492237705837562338123847733827381347247881788951924978268473462940849975815789988184117335330045202659487329682560334286913644881513562933212148403448531790565876709778109662749452183751674718447857720747138591903158203625643092069240642602010723664617267248312802743850725920027385307693786124686549820284012730989208602026460186439948387094650824078848460386019646538086203646999699070024428751358296985017009719385122471818306256672735912425296055945557475047399122852110975172410312876778585540927415104715312826006845551256950826604137102048092226930780793710985721994638167723792120936652466538556364411589262660299732509449663956226819145252112296717398419639439463767368564365794255556211008891802233036539466182309909093751896556724497142330646115754602559763800821809388942465761989885650911297138649055987929442783285457185389716380194707457867653245483958209199375694236031276525175949278577569027119387270829537142295472290058081975676123837757448565038957207991238116121435651138012770546888608460607387782247666781710189148158489184011018490330310335645597473434464796165536388326501681118646101806476069634732619257345369477359971553649177772997976861135487310451353384461291236183450353450869868226896876584205098463061465291197534112673240948565184354020193436692508440055801825093990566481395967488166054191651469263092205394310748234237780788406852874858392501531306807021497996503551774029030616712215763750046919964690739207717338525934658477064162466000658506169588522089512788938740655340549970870158723173361687289057319810405614167291035664833900667031975832832375617554468862378023086465077128618524533327119743408463921216812982964194907178915625727295856997085667607618650544013701940723175505080629149624222408022374073794207677791552565476561106063626820456687366035451785650645570265185874337808584685598944228419022193309376250787373567848953774625620806000525764820901808815400486361111989039602891019624575230796559962830805549774778590160696135768934218828392438179040478464981261471367068796353720389867986515981554781351484017830846119203259136806208241112257025797623676482903309478098311516706043611611328699519971603571416817260681798901900531527079870167151425070966832739558361816)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [493794572662643111052543906603652762798905646337358386316006584310597218104963062449482079722401813777386136993383527,591090220333690328207181360599372777709806192327453653115693430202213360277165641435923028029812463324275389921084526,142241513373874291628964744100691362928,3138925056327962113469850160659351575793254524898924578018,1034939117892732830432589280910537492675530634636900914518032860954567837834711485117106341196,1034939117892732830432589280910537492675530634636900914518032860954543658727771160804296082771,72155466963284900683663371278835507033576619570931474197879945617096932247633582808981986198233129224134683903334,16020937708524718350793096600367756448954923146599988130313910315518155605714860953341978279527879,1075146929833856964442346071020888112580296008583307386513827245788453868948667310997719682161974259598817,134471353617613855778234573203020553415431073056227,8807603649198956252715677903384629233446852306204638987666886967491568033404805989217408289213352162604729855]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 458726786593769405249531890806255176708125678900325885197178232402396497131134480727139190468367291882170441207664217730906575486880250606009577919191030090030200289683462135783896211753372488408878914684635000246262858578345412102219733919217509760811209302430054733570796258036509321977221177233021749928637584605572034285532734400149933499726983147199505391248363238697140839365094685485035027539799005100911713652003273052405756308410736335020462986213834632715997489257263969919799625238505856552365105172032580200043745727773281450454474857435251887083289115453258631787805224457219190588070710531584896415536226826612143385036978226777541571168775603999916758303554299634869037402468720386244869078384686001327690133872927125469479186531104350912940854857444233454877384359181146167382890723695100034362631394316119627655755537956078681222015979433843026836071388958880884778639763891507346400406403503202867895403818736952655026874845753236724256144144908854489068446476690613319504233537734536555862315910075771733320345430223798558551835599438736703640150506950975654980306039279649039329064832427899736069781925217237052580118522774923527720534987842800567317553744998307943260821003416918694074929237911401824608076902969214045335148099383932054279782031451920228587195900962498855246420597873123354877783031976620823776785903924608701037301666595425530053252165713665946921884367352554744744001368500805576205366186968070956742952939328963054318619181770474794001688436623074776318527785630321762856936890506390325389563635945814729279442648998827995619417444052782250755371873837983709488086499360275550610236701862613514756405624723235798142573523438848205078359515831707685589653755669299945692836139156096614837738162903805967337613819247427220157553323704537002554522427042213972906619947625079181655752861222128474320358241589628865470886536692495749752926143061669056250436435318808087341660223065849101444461943010328654204112379475117130467374576271025517658371696825861423168162070485299882048471422455070248594028684132965479906616017606747376283715919191551640662294984177705472697426165342829906922300478085646295492764812779058923862421520536829225945450774306791856951857389566650258953432008851386685786568115303974946581042075621615067605492737687316889138181541325412772698657213084399993248286994655702256717019722256984874885020880696051528367711787483828356834350051112346090590535115296305178155290469322263560338189962974870539153923286239266721835302184871831241463358030887964050524448060240500997681846285517397797625336682558539858901861428516624870787813680792054219347017018686536211579245432534555875777542417432116361505477998107226341960980116559082002458031707869789382946392505308518780092736546508060412884567940890077920758713368531077240)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [126335341539640238089915683704899596273868485673449818666752058221990192715792378027427590]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 263 s27 17920 (Replay.Compact.unpack 263 17920 74885920371979198971114574057574571853266940363189650384673249573754374415993517267893616171530945700221528229302442828070881967700734721498095263470938924683729420575032792796121694619212209719515804051489771149825661242355328739456587459947229827374940349105081674987879108478803753635474016971261669362508490171916727210475484709301132801830640864028423282038136734243302358450315335383598693258391342885329974936308870710775797717825909512839110708422646335525453102641117091271759554580745152348997527221522210117905196981601300976509219638757759195574433950416877681450925445187542571071767567598941897385970026760748606164428356469860753708251261141145855930004684080149266839275995279405432036114047256545467007078585539348955552702227676527973677669392974854153835385791425310966112904335394252422024267028647460428396597877133326322176588722789745587753366889694603025402375383721953156598819739574801611702613561821333105604835404387417355958876841567979965399723001555551573702731781546191312163829371217084124891076392277926152487855100829173031110051705454879488576041637994851748927172496852842426915485872865193583516570749365605338031937877097578391095505042570488289261242160819737674259934248820421646004796779555605307979489633957324171375547100730582105070936522587261956433480445231723607691210527495641645583404476124122285851410568856722824855988893276016223816647716050939718809607323531041618023225230)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594649848264903336243120906877703168431722322807043862880391004168 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))) 18182
  rw [show get s28 18182 = 32566525367594649848264903336243120906877703168431722322807043862880391004168 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594649848264903336243120906877703168431722322807043862880391004168)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b100 : f 100 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594649848264903336243120906877703168431722322807043862880391004168 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594649848264903336243120906877703168431722322807043862880391004168 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=181 ∨ z.val=201 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b56,b61,b63,b65,b76,b77,b84,b86,b90,b100,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b90 : total t p u 90 = true := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b100 : total t p u 100 = true := by
    have eq : total t p u 100 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b56 b61 b63 b65 b76 b77 b84 b86 b90 b100 b112 b113 b125 b127
