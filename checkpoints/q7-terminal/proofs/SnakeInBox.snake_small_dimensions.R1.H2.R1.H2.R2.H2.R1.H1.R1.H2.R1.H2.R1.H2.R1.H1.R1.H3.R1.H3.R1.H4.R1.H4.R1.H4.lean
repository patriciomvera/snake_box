import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 22541129293831) (leaf 22541666164743))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 14844279480323) (leaf 41233498071043)) (.fork (leaf 42334217707533) (leaf 42334217674757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43433863536647) (.fork (leaf 668530540958528860065840054278) (leaf 61028197326863))) (.fork (.fork (leaf 4210959) (leaf 4292879)) (.fork (leaf 79716807745545) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 4243733)) (.fork (leaf 30238247673863) (leaf 47832447000599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4325655) (leaf 48930482233365))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 53332286906393) (leaf 4260121)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85216110813211) (leaf 85216110829595))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51129505521691) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (leaf 53328528777241) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 4210983) (leaf 4260135))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358439) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 66527500378153) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95110776053797))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (leaf 4210991) (.fork (leaf 4309295) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 64324987412501)) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 4374837))) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 31339772715033) (leaf 66524279136297))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723570810925) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823216705583) (leaf 69823216672815))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216672799) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4391237))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 44535523123271) (leaf 812149115899509319876720754696))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156043) (.fork (leaf 4292939) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4391245) (leaf 827006209981051255051862458382))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 69826438225999) (leaf 4292943)))) (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 53331750395921) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4325717) (leaf 4391253)))) (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 53332555817045))) (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 68725987057741) (leaf 68725718556749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825498701855)) (.fork (leaf 53332690051105) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801348558915) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031237))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 61029942616163) (leaf 56631493189671))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 906244043975736062012593651758))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 39, 23, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211055) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (leaf 67627817787491) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325749) (.fork (leaf 4358517) (leaf 69827109511283))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440148023)))) (.fork (.fork (leaf 70927023808631) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4358525))) (.fork (leaf 4391293) (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4325759))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808609) (leaf 70927023808577))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4571523)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 114912455172233) (leaf 85221614641283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 117110136348821)) (.fork (leaf 1000319630567095617528907464724) (leaf 4424085))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1005271995260933923337441165334))) (.fork (leaf 135804115935383) (.fork (leaf 4407703) (leaf 87421711769627)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 105014032031887) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 124805778268291)) (.fork (leaf 99517413499013) (leaf 1044890912811712427400822308902)))) (.fork (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 97318390046765) (leaf 130304007577645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 4407727)) (.fork (leaf 4489647) (leaf 4555183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 136902151184565)) (.fork (leaf 1089462194798065810292098662456) (leaf 4473273))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522425) (.fork (leaf 138001528610971) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 105015642808479)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197744825) (.fork (leaf 141300197744801) (leaf 141300197695649))) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517))) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 122609976598727)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 128106595147973) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 132506789224649)) (.fork (leaf 4473289) (leaf 131405532684431))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))) (.fork (leaf 132507191877839) (.fork (leaf 4489679) (leaf 4587983)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))) (.fork (.fork (leaf 132505178546321) (leaf 120410953392339)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 138003542139035)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 4440541) (leaf 122610245099727)) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4588003) (.fork (leaf 134705544192197) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (.fork (leaf 138004750229731) (leaf 132507057873069)) (.fork (leaf 132507057823917) (leaf 139104396091565))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363537) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 139104664576181))) (.fork (.fork (leaf 139104664330421) (leaf 4497955)) (.fork (leaf 139105067229403) (leaf 139105067229371))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1515577) (leaf 1564735))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 117107719839761))) (.fork (.fork (leaf 137998441078801) (leaf 99517546799151)) (.fork (leaf 9663807499) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 548875) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 98965710602256) (leaf 100065222246416))))) :=
  ⟨⟨⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 138548129792016))) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))))) :=
  ⟨⟨⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (.fork (leaf 548899) (leaf 13825064995))) (.fork (.fork (leaf 13825761358) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))))) :=
  ⟨⟨⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 116559910174766) (.fork (leaf 138550143057966) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 113261777895476))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 13087719478))))) :=
  ⟨⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 117659958689846) (leaf 138550679928886)) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13825065027))))) :=
  ⟨⟨⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 113263120072776)))) (.fork (.fork (leaf 138551887888456) (.fork (leaf 138552290541646) (leaf 138552693194836))) (.fork (.fork (leaf 138552827412566) (leaf 2433035)) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 61 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))) (.fork (leaf 2891787) (.fork (leaf 3088395) (leaf 3088523)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3530891) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (leaf 25301221392))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133059600) (.fork (leaf 2433171) (leaf 2728083))) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3121299)))) (.fork (.fork (leaf 3285139) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 4071571))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4169875) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2891811)))) (.fork (.fork (leaf 3088419) (.fork (leaf 3088547) (leaf 3285155))) (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (leaf 4071459))))) :=
  ⟨⟨⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071587) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (leaf 23690854446) (.fork (leaf 25301467182) (leaf 26912079918)))) (.fork (.fork (leaf 30133305390) (.fork (leaf 33354530862) (leaf 34159837230))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 22348726324))))) :=
  ⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796))) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 30133354548)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 20335476790) (leaf 21543436342))) (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 23690919990) (leaf 25301532726))))) :=
  ⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩,⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912145462) (.fork (leaf 28925411382) (leaf 30133370934))) (.fork (leaf 31072895030) (.fork (leaf 33354596406) (leaf 34159902774)))) (.fork (.fork (leaf 17516986432) (.fork (leaf 18859163712) (leaf 20335558720))) (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 23691001920))))) :=
  ⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩,⟨(endpointC h 26 0 38 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 1 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301614656) (.fork (leaf 25704267840) (leaf 26912227392))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 29462364224) (leaf 30133452864)))) (.fork (.fork (leaf 33354678336) (.fork (leaf 34159984704) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))))) :=
  ⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 2891843) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3530819))) (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743811))))) :=
  ⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169795))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 23691067464) (leaf 25301680200)))) (.fork (.fork (leaf 26912292936) (.fork (leaf 28925558856) (leaf 30133518408))) (.fork (.fork (leaf 33354743880) (leaf 34160050248)) (.fork (leaf 21543632974) (leaf 22080503886))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 33354793038)))) (.fork (.fork (leaf 23691165780) (.fork (leaf 25301778516) (leaf 25570213972))) (.fork (.fork (leaf 30133616724) (leaf 33354842196)) (.fork (leaf 21543698518) (leaf 30133633110))))) :=
  ⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20336050300))) (.fork (.fork (leaf 22080880764) (leaf 22483533948)) (.fork (leaf 22886187132) (leaf 23691493500)))) (.fork (.fork (leaf 25302106236) (.fork (leaf 26912718972) (leaf 29328638076))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31610339452) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 22541129293831) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 14844279480323) (leaf 41233498071043)) (.fork (leaf 42334217707533) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 43433863536647) (.fork (leaf 668530540958528860065840054278) (leaf 61028197326863))) (.fork (.fork (leaf 4210959) (leaf 4292879)) (.fork (leaf 79716807745545) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 4243733)) (.fork (leaf 30238247673863) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4325655) (leaf 48930482233365))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 53332286906393) (leaf 4260121)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85216110813211) (leaf 85216110829595))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 51129505521691) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (leaf 53328528777241) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 66527500378153) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95110776053797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (leaf 4210991) (.fork (leaf 4309295) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 64324987412501)) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))))) (.fork (.fork (.fork (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 4374837))) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 31339772715033) (leaf 66524279136297))))) (.fork (.fork (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723570810925) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823216705583) (leaf 69823216672815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823216672799) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4391237))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 44535523123271) (leaf 812149115899509319876720754696)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 44535523156043) (.fork (leaf 4292939) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4391245) (leaf 827006209981051255051862458382))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 69826438225999) (leaf 4292943)))) (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 53331750395921) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044))) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4325717) (leaf 4391253)))) (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 53332555817045))) (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 68725987057741) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825498701855)) (.fork (leaf 53332690051105) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801348558915) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031237))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 61029942616163) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 906244043975736062012593651758)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (leaf 67627817787491) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004))))) (.fork (.fork (.fork (leaf 4325749) (.fork (leaf 4358517) (leaf 69827109511283))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440148023)))) (.fork (.fork (leaf 70927023808631) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4358525))) (.fork (leaf 4391293) (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4325759))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4571523)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 114912455172233) (leaf 85221614641283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 117110136348821)) (.fork (leaf 1000319630567095617528907464724) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1005271995260933923337441165334))) (.fork (leaf 135804115935383) (.fork (leaf 4407703) (leaf 87421711769627)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 105014032031887) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 124805778268291)) (.fork (leaf 99517413499013) (leaf 1044890912811712427400822308902)))) (.fork (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 97318390046765) (leaf 130304007577645)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 4407727)) (.fork (leaf 4489647) (leaf 4555183))))) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 136902151184565)) (.fork (leaf 1089462194798065810292098662456) (leaf 4473273))))) (.fork (.fork (.fork (leaf 4522425) (.fork (leaf 138001528610971) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 106115691307167) (leaf 105015642808479)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141300197744825) (.fork (leaf 141300197744801) (leaf 141300197695649))) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517))) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 122609976598727)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 128106595147973) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 132506789224649)) (.fork (leaf 4473289) (leaf 131405532684431)))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))) (.fork (leaf 132507191877839) (.fork (leaf 4489679) (leaf 4587983)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))) (.fork (.fork (leaf 132505178546321) (leaf 120410953392339)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 138003542139035)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 4440541) (leaf 122610245099727)) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4588003) (.fork (leaf 134705544192197) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (.fork (leaf 138004750229731) (leaf 132507057873069)) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363537) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 139104664576181))) (.fork (.fork (leaf 139104664330421) (leaf 4497955)) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4588029))) (.fork (.fork (leaf 4432411) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1515577) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 117107719839761))) (.fork (.fork (leaf 137998441078801) (leaf 99517546799151)) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 548875) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 98965710602256) (leaf 100065222246416))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 138548129792016))) (.fork (leaf 1204259) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (.fork (leaf 548899) (leaf 13825064995))) (.fork (.fork (leaf 13825761358) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 116559910174766) (.fork (leaf 138550143057966) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 113261777895476))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 117659958689846) (leaf 138550679928886)) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13825065027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 113263120072776)))) (.fork (.fork (leaf 138551887888456) (.fork (leaf 138552290541646) (leaf 138552693194836))) (.fork (.fork (leaf 138552827412566) (leaf 2433035)) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947))) (.fork (leaf 2891787) (.fork (leaf 3088395) (leaf 3088523)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3530891) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (leaf 25301221392)))))) (.fork (.fork (.fork (.fork (leaf 30133059600) (.fork (leaf 2433171) (leaf 2728083))) (.fork (leaf 2891923) (.fork (leaf 3088531) (leaf 3121299)))) (.fork (.fork (leaf 3285139) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 4071571))))) (.fork (.fork (.fork (leaf 4169875) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2891811)))) (.fork (.fork (leaf 3088419) (.fork (leaf 3088547) (leaf 3285155))) (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (leaf 4071459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071587) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (leaf 23690854446) (.fork (leaf 25301467182) (leaf 26912079918)))) (.fork (.fork (leaf 30133305390) (.fork (leaf 33354530862) (leaf 34159837230))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 22348726324))))) (.fork (.fork (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796))) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 30133354548)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 20335476790) (leaf 21543436342))) (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 23690919990) (leaf 25301532726)))))) (.fork (.fork (.fork (.fork (leaf 26912145462) (.fork (leaf 28925411382) (leaf 30133370934))) (.fork (leaf 31072895030) (.fork (leaf 33354596406) (leaf 34159902774)))) (.fork (.fork (leaf 17516986432) (.fork (leaf 18859163712) (leaf 20335558720))) (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 25301614656) (.fork (leaf 25704267840) (leaf 26912227392))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 29462364224) (leaf 30133452864)))) (.fork (.fork (leaf 33354678336) (.fork (leaf 34159984704) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 2891843) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3530819))) (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743811))))) (.fork (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169795))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 23691067464) (leaf 25301680200)))) (.fork (.fork (leaf 26912292936) (.fork (leaf 28925558856) (leaf 30133518408))) (.fork (.fork (leaf 33354743880) (leaf 34160050248)) (.fork (leaf 21543632974) (leaf 22080503886)))))) (.fork (.fork (.fork (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 33354793038)))) (.fork (.fork (leaf 23691165780) (.fork (leaf 25301778516) (leaf 25570213972))) (.fork (.fork (leaf 30133616724) (leaf 33354842196)) (.fork (leaf 21543698518) (leaf 30133633110))))) (.fork (.fork (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20336050300))) (.fork (.fork (leaf 22080880764) (leaf 22483533948)) (.fork (leaf 22886187132) (leaf 23691493500)))) (.fork (.fork (leaf 25302106236) (.fork (leaf 26912718972) (leaf 29328638076))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31610339452) (leaf 33355169916)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,249914984625692740376979467474434691079,186104251986542214890497126556064026639,249914984625695158228834904699001540625,26611551472501694385986224773140501,204715715923834479875035254791665913883,2795589178279578608743152335584827031729545696354209435679,42512821916204311943080085215842336,252573765106100831984798803976665862179,32886730854116157514563312765433374896712696565804,36348583891762914624401709066096687,329669314529127012267222960764056244273,40161567950068951842328705229721652,249914984625695158228618696732784169013,43567269502090665129625028923592760,1355845137446244631239427649645437260959812,196739373710084838569004015051107209286,140940972103,145237708872,41216362200273177183272971102195787,337644682622678749505226878858565652557,42269670743487100654289191162679375,146314006608,139865002065,3347527697054309484932488564818,129667797076,142013272149,3288099320137791868688260272214,3288099321908733349556975439959,30506011848043778176203174583111769,3268289863133344097525284802650,249914984615784381850534671952799076491,742375610405683297583680990595318903664909443448737936,1644360053834124851057981014944967000494253,1312286335618724746011336483952857275863220,1377623212093517935582562492290988233232580,196739374185455023761037313553412002018,50423591091009327278463446027191403643877008336100470211514639,24016036828635119678110564402598161,291377246233548211247419669,2177964678688214697677821434983189379027222,26936109646286007343011323707789591,10544766670267242310718799113820731568167704322601132757273,43162096766047774152942870219264282,2177966007916210485012578995696456264323356,751328401830199965595201289394025873053751355124289930,227087665455003420822987260097587361783193712026374422439059853345731582726539,43242750948432238402841872903016845,253903155380969617994779996593158066575,1807715528375983369304425462182405211591058,1860308495296759176434095741170369960313360361322777280244230815576604847397507554,28336847227112880116195,233962301564917945434110981500853195236,318186073250923326373371616316594407573423866751574568630522428012640324677796824676412477683738862212542246017387477370290344447]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 187741545824228091875827079837729956650404651421737462913475753016480585931918601789919319354397755848552984423463088429397343818271872471154264091024613651454602821809761098161874851231488160845264554556346240664811679972968907985681874029141520752891739629560563439701548609279972165586239958889069784242721679685964591427707056910582766794533565598857343221183990445785621315074513076366527926292778409563082721509957633477552214556731437961469112954345706773211143785015200524709554161463823899729027703167000740636133039925416765288526072556555472105808727877877133253786736875552862494845440663802290742001696108565460062006006607143156779965298288050197044252855341174498414659595247874573564818243305620523176072446496065586912101519600182478119500019537446808903045246196395187610133828012468373308949031353452874323675044402382776046456744280683070679549577110624829268453384212597004173256295542829811870953368571464191715515862586287634384653394521254391651797023892295956134843582976980779868750238112385267176552504559824557271999717981507414081227911153177520469269693255562645960956954078805895665728025655481013825013810292492825094035600953702150067573777665858415081416695320947209994073945876877464522183065706841999360992252471042420438350006427250991897031888899163616195995273983502585125735473906143269695668581378057129358497895729375383764433245744773050239407734506553514746070377874597024391229857607568653675846102034596443885661249562545307809794463863172789808326474190193288665222989803178115737922382376866089606806665288433694943045017320100496592175171813223305350600985162524998556855137985005848775174973016529607589389409258807231041229206078408732492136794639286083104500613764384747792921375206714479745196767896882987674646663271079188738432312524044317524425691866798713904782948777921252724884865989396006927054863330006585150857365760059933653489745093660437832772946361130547221885820230298201410446648287242091010978356373340977903880971479578990061310779330013868084085318100089103511488619150699369192409994930385540081118643143741615235975391614540777728574444476040665667069066755727349860190155928009010871879792769143704026185365101777977020821811326755195401431202865108344967836096979441143610733724236449160283373891233543255580247605872479841571191827879677340345820562043474367570321476951167500248475346501358895817116216860185193369429052552382436172623873384112221857266481922496290200193718030759225307311338084871503601234008693715147909231351210801152664767525676299659219353835048331933451770114291417860969405235861121112170325857283530564594670368799317558253191724558258022207825504037976083224050394146286151475063108565974508711016970179778972655811675013087881253129299064863116824236408984904652791908626312211882993492348266381775673997479967170838792921079541528020004850411524856642394789453673060265028387642182841009018966094773313617749902593101865381450953668639356959989453148656711222274243380734870285230699660760117427572922523514489387426335017252437589669375392306900728824038274020351283174)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2911758290802637286683556647514,4912455596463784758257670165084,4437082994599965164110731022941,13484440876179365035361626389238914547962860929981254151061677332203394260873749621874975691608671,4575714140242945341170752361056,200727545010123037155373195676716569191,41945152189828673927506035142103656,30830976061325863755319075577107056,30506011848044368562085525836173937,218009618434841479800169116966624727667,18323786504437676807395361303458675181473150897303441578390629849367392743966236403046325862634103,233962301564954213651421278145123488377,1916619174420104918231852760711298420085370,200727545178486508832921899181491556989,904031575804392245143645056591249485087655456158093952,253903155380969617994779963607809233537,1644360053834124834132871930343378427253380,30506011845625926320801133582652038,30506011848043777960030392468935308,206045106109543777467506061348937241234,43486615319706200879726026239840924,18423910896746469645376038363264040611988235888968044676706289607400452547174146605258042912117408,138791064226,138791326371,138790015652,138790802085,138792243878,138793161383,138793685672,41944676733798531495709248820712105,139867361962,139863954092,139865789101,145237447343,145236660912,145236923057,145237971634,145238233779,18056788124947563047095983590187481167147812832008859982147249648389615278243656334293455601767092,18056788124947563224964394007516148842290896049187994981871641831056008531805599010722846303425205,146312958646,140938351287,140939399864,42593713841115384949275560861864633,142012093115,142012289724,142013141693,42918232394773811676058716882440894,42918707850803954107855503203832511,143087669952,143086883521,43242988661935772078342186262139587,144159052484,144159969989,144159576775,144160363208,147385389769,147386045130,147385520843,148457951948,148461097677,149531693774,150607008463,150605435600,42918886068220688735045050043634387,43243404621879115461828206064210644,43567923175537542188611362084786901,127616597381139409817474135336864092886,43163225779453746131677400647471831,44461220852975272587126889360790232,40242836246231619887554211526120153,13551190471051893490257858460789069163461106276251194625534852888275477394331761705374457096409818,26936753373896771997326899487871707,5031294213900534324130001359580,2931508511770125558515583161053,32291636424574613711617968346075870,4437086614293784211702045217503,4437010451524426632295009489632,30830500683885788332523516058833633,3723878398533908730527935632098,3723878398533872701730916668131,3723878398533908756916214698724,3723878398533908756920510714599,4417277155518394959670354580200,3624823851102008771389601288937,4516285764802221305012859179754,4516285765982939033117443494635,4912455596463784758257938600684,3307908780684068547398021354221,3307889435804919377075756274414,2733473164185317259833700913904,4357848779192263241168394654449,2931567749578026538715247284978,2931509719957967308410813944563,3248480404358026903089242706676,3248480404358026903088705835765,5031297842006212819711761978102,3288099321908733349558586053368,3288099321908679299764377228025,4575714142308998702820921643770,4575714142308998702819847901947,4912455596463820795851050586876,4912437462133768681051288769277,4714346501600092891192249684736,3684259480983130226464554357505,4437086614293820249297305211650,4437086614293820249295157203715,3169281252668908119269104423684,3307908780684086572791647113989,3307908780684086572792722690822,2931567749578026538715785073416,2931567748397308810611199841034,3248480404358026903089244672779,3248480404357900795702069695245,24014927634359034497631122274652943,220665883688486002845391156710414390032,40242836246231324739633639013782290,3307929330356966659838521578259,41216391921713714539212265485669140,30506011848043778176238358955201302,233962301555043439782256570371100021528,28559851265248772581947881634042649,4549711394572603867728902718383357571207631645,34888101768912445249870628528558878,36347989618887365047954577283879718,36347989610424589072672802137445160,26936753373896771997313699174060842,30506011840787714159041206554366764,372203474579307724337596985681841820462,5531221893601067047596593882825090231511880496,353584951541336113086410922290035364659,30506011848043777960030392469328693,18290419860119582554581718187663364730595677700954200444591999786604642617264036646293923319354166,3961659608259324773984574411575,150108459044353448831297254491902547917259137291166709009218301017216778265973140503933271714102874936,36348613544293942338457013966607164,153389335131527966717856007832578979965288891437506527663856956926831707764772204388768541479637455681,2552298233042395340133582227306962170636684942509248911532587311752224342002497894105619282347710318081007300736280793925,4605885061735050920875555598303799536587138718320664304011925726174439135487964300770125278970879893494141767,26286993318060046824709804441834312,265862475865002155865607695309296112457,43486476661956663344217073532375886,265862476172013705378482625205320029011,751327671079381300143742187551609514912241527158018900,353595011675925481313622101479824364373,36348613616830967308897256181633882,36348613616830967416983647238525788,24015571422418008684149211246236509,1229688496491343455809926527256385525470488569293841114271574644202367061017598682730155127638769442853726,36348613544294680244259755021210463,36997412993724048735567014504174433,2931567749430542671314674815842,337644682622688423272516633379289797475,2931567750906282192812317610852,200727545178486508242608070025156170599,40242836246231324307301269463536488,26611393006504373730557868005102441,110356576607101798487468609130603525259917163533162,11330096293040006539402480719477573655202960235,3723877189607836898926196953964,1595459959802725429652189596414422045134519129371415406,3248480404358008888690196353904,397739251164516792961962867,52093929536524157817719,138253991962742876746046859520825103225,234617179610039283159018800368784085886,3971604240612295381216374363008,34238985495088146722386423364817793,249905249059174629048298761330619093891,337644682622696886934710375181049500548,3836087548218650282393803440915119821295817606,3307889435804919377075757355912,40242836260739172444772137492321163,12163081962518817783149456122192284835645991449880456336271,212686865177196978851373818865549480850,993845963730354090201080174089524756296421469681980307,206045106109543777319787973784808133525,24015403000916416018380011912565654,30506011845625926572996116450415512,30506011845625926320801133582128026,3723877189608053087101741962140,24016086405474498940258565040116638,372203474579310141894088338353777873824,30830530399283615249872344632398753,329669314529122173022133540928552866726,3723878398533908730527935533993,196739779833647096794409754901029819307,353584951580955029456525739244800512941,353584951561122601090581810463697343407,289786957275600183955413381805773591474,350936555684355638941192705867319153588,40242836260739172552926703639761845,24989711416483701102559725712348087,354245183993957794326849152608494523323,24014917721167018437698118224188348,22124680539817591831485038769703506774580433853,348267877318712142683245419468543038399,149835052703755573372786146300302004363782600695662162873833418664947915724398807839587409712965063617,289791500574969112473224703885473125315,38032207387578941901826903192647384625693253116756337915392407841921300907862059034812636177096892334487459959748,346274602856122751956330644648507904966,455767690506018993347859401,26611551472500956462171267321205706,26167181944326327879641550212753254458458412114645561269936054539029693711418038260686,214361554487921277990023597444429127334619644670051172361885207620287519380778509333009363,196739779833645886687998519554443842518,2931567749135250637747737105367,30506011848043777960030392468411353,6154882267792998118155891478051568291361669257871873086426,233962301564954213651421278145392120795,206045106109543777467506034965490144220,30506001937269170889537466087019485,30506011848043777960050183677711326,30506011845625926320820924791428063,4912455596463820795849171538913,30994037522091017587401644041540579,40242806535669791036232736749163492,562241828691506926120847238499054831546791990479896047832214356501104153754728852062471216005184575607781,28559851377683448706738262462960614,24015403025095670316473141196264425,30506011840789780536695022758958058,24015571418791378817263514471896043,40242687687381390667784777257948140,25962445012732919394955619101348847,265865153450081387399248813215248290802,34888101777375073651259213396513779,265862475835275876673440246468148990965,354244615838900884223001227105633670134,690826548426544784461792380836270966008948616911813881244237546833367235885801766083689329424838054563803689323172859,35374939035030261663501588951110652,35537218121317955232211248051065854,2880198475795562189463892283293154733560831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 446149758954231803657051420252660602971639312077409478651690362774135142082801778566208018376498144232030232875843239207439257655521457649532365887826943620852646011075101144191733969661316334305075387285193712649288512029361873145793663343863300517897158529123507375375822576866173227474074686234409432411450765098393803383874796427245196479758838175284164308897441480602848209082067495172703067809812963702001772402298696108140964497120543800053308458777777724910914652756620621666457956670761912338314008512108947549250924398787338316455121601190352199548227457490548347996329923826715226499165694641383190940067848159733808628615237504306437892432738645379879519133333820448729557767144640369657011232442663686663242856678639909527272647036085361852712960767819574784828212021573365864908208603339483572637945229615149959942403516782984327263739913590153996044928147606989983732401391424575186592218941847856101556527980126035504283137203255089149534005725476574319334800524255563097669242473156856191829355039330723649056829996904614193781049003649759344905520474640759731030308769073674157898561264802610043412692707958177646197125305299972905476540984134660525332172343178275532197409483825724865840356023462045693400029151560860919714669865396429704868928008022418409455111150225239995918290402201514243340747274384960684434563793153308971372861150569035414552766609896527300502031125218844141371207394368353083558367126677374147004476459113743436152377692435794736295628201820165184675592157727953920157610498913034580245870596222704353656565414233069556186044739048773488179386772154082414958314370654611119941837087427420307752546746603495407517445458053593649985203461940355867629419209088162989518505354045664329880396469411994328781160545645021161842860589758144933465052949609101902679019330270502076892818656944570560442478764836042103698876275276164862422282834079279539702972225575853329273826301823260288145065915614797563893856762107615472498077685824476392051139092584010110947739611853512229004744154275313473469541167806987730047126372839238528252715716722618951724410364605459676641792111954728556606981435668503303564657168651716095918124132289319515704573086238288233802220167880424328969727956568097316942423699809063106553038444398790767173137638781395564901795271554505971236585187925102582075418944046277745077238212004693154463087798197926865885881396747215578364183221390858611864328194055309980812352598364025281857798317522570560324946561167218318087080692538200378471194224572584443367872670118981250904635778264687855498287929300173960194530371867471226081094347143435370917219269890206984624910913702323873092699777551469763772129290106011286487411648273442040044181136759142000635083427856284105749422404107825848292271497012931375633627939589882109102039789273732925365035313514186949304701302541642547789664745728850585284962968767202802908627390263188527286802857101078767321623724834827599040431357571430968255650190488777274797683938583481385937858321219980360419067999263811178379729308566229400943437904870481803925021507570410375042731840522314922950104794978252375733610335148235120540797434853357762387361055501782753086953060628688954243200711994656367413740270334683880654387638558938858737636926960201369026306538458579793979131734491678770596934363878352982905471647799804400632434654323220529077390054598024370506181759477394375212055950734896373177128158796739530557449190293883103235643474215545428089362266284934916754246080880578592263607012607734613812750045246497494985359108800583820624570931167160554297961107844786415302661968950124452814192313548252558036861954524456042401888218664659874356132588348128057798744394439951249628614276270911878015135502478985506897788125199298578690767154114171041025891916102389890597553364008744018044754522463816373833915081155745549580945931118628259831795078082276686661202126261384599260694905626692019246423033410676343406741421226182395957775297915735970646236630963664893436033625716326260271975056677775812125068142854853342553618434493251060664)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [351586728002387962581041538487933834240,150928678066147079334972392889627888036981295338162308470120660624445120005764277298250592140507845638,30506001937267399876005604162311175,42269383506330724898931301593289743,200727545010051708318298544116743771152,36348613616830967290882857672152082,200727545178482882498184913062997464083,150928678066147079334972397412977391514069993246317120341674844710239150275560686322138363200830280725,27422946905149826026989546490663964,484814970777868088527393821,23853123972658047252902510973785118,4437086614293694133112160031777,24016086405474351366305971874010146,4912451969686361943163406816291,4437082994599965161911707767844,5239044458524485725745940960294,5318272621038750063339484910632,3723874771756197669658719720491,3723877189607836898917606003756,3723877190198438934259764466733,26611719832346299201820073306657838,15577564092362419610404890259657775,30506011848043777959997407119578160,1484751216127785373919611343037419485392744503099003956,48552154674371923907637,55635704398676391728182,26773830569670458164952863059579959,3169280052007283877461758481464,2700651024622558960846742299249443842987069,30506011840789337598651277476893763,102823138373,43242770778445114142980012639425606,43567457716127399983701145887609928,4714346501600092891179362194506,679751948998389947358696851769550782488603470463942303001298351926594664083978027005734611025190050755585452584047692,4437010450491282843585693619277,4516285765540217175348414256209,24015403004543193477223899436586067,40242687687381390649757184340431959,30506011848043777960028193713591384,102820713565,26611551483382469574447648922145887,1921986594551649649267268345641602916652130,1922051727291380289608230757603231918036083,26611551472500808888218682208195701,4642603440592796584857037585744836933252532967458736509778046393104472646463374626799623975464696449817744502,24978212248225577971147242550317964785070707831,249905167909729173813321260888786506872,30506011848043778176170189234279549,30506011848043777960028189687059582,30507170559920549075967694290588799,11330145295695090796410666288185233365271647360,30506001942105612037756732144653444,2232717268081003729805902880511976926168950113760025041913413887870162777590077854986291745925,3179183572912907672899575452813,47371563053654512604302,213350911039757357404988684168257967251,904041075565377921905630841241999991822377204750488724,388071239078751689385284760,35780706147935804951503742209397914,2052652361666616801837239256099342342263965,3773497558581160744200061097118,27259933196203300482033747535341483843444765961612389750640199019507827371845968041122,223313372743297440420189614152201595064595698341974076174823072921781374593290122842707107,186104251976636276724574855098521621668,253903155390880393044806541060623799463,3723878398533908756916214207656,3763488853013203693685460866218,3248457433439234608620227499180,30830530399284352705286530546439341,10293784030392132459183628991400612472475202569637131677642456615377461782218493379117155019507601734155474094,4549891071638355204385110300131858758770988207,2060145019929749903983484867761,26611719850481367213785215750378676,170161711596484910754253942039917302967,43243127347495326209808013375739064,3258340395667877285907342202041,8762912169371864912962428359251132,696978715322154366013312344543984573584573,27098557106925415671032146865624254,253903156014802173287360057389281416383,2089601579483013497398343162852703047744652114068231850524833816351938,36541956938209240966662420811063165305217582470339,37484279964356260222626800415052997,1069699889406013868998261839048,26936278010966315509361283783070922,32291636445128713828308099138688203,19798018787551937914011741786412237,50420795537760240583933042384109827473622100230594404563621070,186104251986525289929022521747618108623,1592496034749919884308940558649428019412092296559891668,14318020388172696730525442357800960131483145433,4912451969686253803995791791324,676050796102896854757154394529233838993325533219262192276865843631994838024387345576819068018879021967369018248631521,233962301564954213651403263748224849125,121318374137635441846346189523385607780664565601514,25962445012733952412619347715986669,17971762403844158671214626427550100491939126167674594705140007674965783451622801773808,364228998753262976376489969407509435636,24015403004543045903271312713061621,356243407552692432836389369606797595896,25513157709174282682218376104739414928141933905928956340704508,196739780002063761798353350045605303550,24015571418791378817272311907095807,36348613544294680118145767288313088,30506001937267399875972618813478145,7405826668990339655455143555888901741899178205972399232259,27586176753566502289896292148352262,26936753373896624423361113792877832,4912455596463658589289255048467,1484751216127785373920747068845963134423286490103026966,13070103765463135331502226614322835946057890073998031688984,43162166088271974506668072732366105,2700641055006645235189246708636377554588957,26611551472500956498200073198605604,24015403000916268444427422236153125,6154882267792998118155891478051568291361669257871873086768,6179773370365046343920812036998806141670727433128468092226,353584464723875827563219691251489117507,22534485036007359678467136828685431298629410936016012583123939159025059362245140722856763616165086233418264639328747973855199980540761599]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 45923872926854374093544235800154741741994855801511490910485747217816953534002910386617015105733471792963369964896160179570988003084294651731549049109770415134419961489445412362296620677230789071939520283740617584887165682135474248810165068147606542558117165806503020647338828906248829376696353170911910268970772472499387271574694418241628296504688363662667384945471353843691999068999993395052369718316209965860104269189353443647798503681716121535128128993994316817229407483001231119653715139452379122131772953370976424794789162392842399716170783195847288112058705435307435834428044428854010066389348746337624815753292865054732738402441720500037659182405645308866949403393876989522826207814352731576908255974323815572470151199441636546164419644580636508496710780330731851404714660344302285543287884797304510997645267253367097499644789724686844595374940951427901168139684099198448454470668990032990581533096998547095528201579338364959289193846165628576065511429580104952096454313438084818058500130872862963007161036319465919126601619377802356871501454469799111910019605881145918543242276342398864736706916518704389658198847305444178770780780169057719959572263761538922066086055697037778013636147588399580008282016221493659047522782250985128275364338510825667191376197907479664737376032615029840576336047897764355850152613160036370322084268551636022340750351559059893968967178051322664629490100527220917801225661831726242038934736415064115244839181979464988419496501347339619670370644627485034291400864132724178836708252691587276606822323573941062753806571628213748509282699264196760827014243256139223819532622171153124601191478038970831031646221466870302604519040587463845774571452742851816153002324799302729210744537617719212265061960427800913817902376726426062180091382815986842598095105503405956509385884448421222562840230582731457242250476237477490518522095082736509699519579806599704899491513131667150171675293730425775705538563291920458457836376334439432737364369267638724937857526433094046761023495150726644419765027678977897121334424452731373611423686871321693186032719132116340003251352546117505385876575260952053852136103763163371362855393847564424350576295620366312343162348732508708931072098493292612008902252684969805809304825364481472895216175877459310392920882516184231981607354631753001238264772800800232797291582524716036620405352327967264210496309741120886884309584316142756994909638672120027262605125730928312665725128506583862614119295452294108563427308357265312636835754290458441858818399460838630673277098033247072572531696057516752358713239112292851155263560398138360513305124831255680940286281398713026627871408972698574483959825423169846306600022230828002330581481056085943959491127478302083337998202320344213564828055893304316898302123496169103442597386122961261549136173794670745619665240401233259831213968857422528266319770152731542971693599946996782238598337845911157377482425924126213804936931262832662251047426654988207170171840928274063374490325182122731651808754760890534583892331025540646654437704929860800437794296726801331726269945173795097791118399160878873975671771341725147518862315111573351580089200722454390657586372377017807639743430875949552067956735131786587070493170204075721712046080841149145845101985179308965059494277944417150034860394748131237005327821558110524273200047298095601092607245780168124945377729713521191413992722737849985645491363126904715640349189680796332795593228352)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [265862394982954168886102676221156922966,1026790974837327368629201711789190555660765719224871211597651918048112339295058890203525650031,253903155380969617552058105838779995761,36348613544294680118145767019419251,84326678776972349105660816650485490290875553448757226431781864770831888249809095906695602066562829331543967766135,233962301564954213651421278145123620472,3268310416200443119517873313402,206045106109543777467506041562559911547,26611551483380846044780974320129661,4575714141275981034693186754175,2177973983284185192088931761632634967266945,185631939644418413812698728752427894909058838599304,74707048357930728204225504126036365826744757728428748241364800951435960082939659722268290969178816723925162104458,8578345653048706904015625995458298298543605100244783847181071970388864933374562237006399903209099,6154882267793845530122598495688452666765642303029004277390,6154882267793087304774549610829844590992506923414267893392,50421923466458612353138603979481534000037986844575945673938578,50420795537758411744181229870139968002038775499134973165966996,6154882267792774865670025688151519981019146487768165914261,33352622107351277749675064399856864095808095302365080037967342765867603606,6154882267793087304780531542498688911340212776073200670359,6154882267793087304773885402539576209488237995195277842072,50420795537767182895105429414234164382530449146500083362633369,6155019954401686078263989662459416028019352516459904603802,6154882267792774865666037841865268278300841433066669086363,50421923466458612353138603315029835002117298347076677840148124,751328401830210852633368594414947307824727480693462685,6154882267793087304774549610869464716878737165356913301150,6154882267793087304785848454501640452344372258737800943264,627197158575734524533245704458109445093130922998456090731070973647872380499848759596886434646657522046625,413056397037228958608561234631176437331284027301062321800835503778,50420795537767182761300958887745553064188239814260673460049571,50420795537760971200713109747628657071840341345303922829694628,6154882267793087304772555768875787343069381454766492882597,6154882267793087304772555687746148928462699758977487738534,26936278010965872715395334322427559,26936109651122743585088175274858155,1236461592267714781626085553877748719286477118828708668342865460492941960240570878610728288096346938906286,8378056120748887229388584639691386575155303205083759816461430650948251390628906217055521802917551,413056397037228952397179275974839684002730805110313054575163348656,1227448751749177882268447123232351051893009482802595846637322301980736771998755341271431440234115464533681,1022711929409460687062027132724957592777321914545730510737687792353158093883199055806752462514,233962301564954217783582022648610592435,1022711928802354380022454934458973087631472704829398777043674234595404912018695739357112932052,6154882267793087304785849428116722549510250861401020634838,220665883797433188340466011341791074008,50420795537767182850503939681786915991916949053106890490844891,21696115886713367581569410883856090192613504910596813965334241,40242836246231619959596417774163682,546372598263754740853189780867413812651339093398211302974371763941,2238256581045630298729169941001233353641332724045729271376008154768985438191589099,406204657773346318562148824215502802992935179760376367237237269611816929040119,50421923466458612353138603979481533993992472266743070218000134,14986306760811619306082875026591624926585430300734121187313145350284336239717287732568876910745358,30506001937267399876005604162705175,233962301555043439782220548170882258733,1005714022273575265425324534318089076109028953578383087736472579257003432422699697996424813228071361550144,2052652364263082182445058595743188119557982,67492325543650333281167563390580427387767894217206419298482574440310450617585484222429836474806882175372222371681,1829383149513114886619742551257786830597413603046375757576269942276933282535375574375875057627,413056397037228952396911443806559191055499986964861092015859013596,66264163690592644929501,49586904598986559374084003451054526624958487096257442205064274221348263910,738902458067670538327981691169282510175290361106496187623605901299,335790076573890902727748840287716309026760484182149431381634473658329857776213066196452729355874819137891395770822379096026224639]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4828014343969402443949050686640403437263150392774315382616470157893140537824148266635815668493238082157773870790945081027708499093654761349943280170548239428932283303343764780562741995741392922292695200444930066520645619196587984703236464880621374179264979422448541481790013973416515558990981091509983005208235347266958377689704254328587995532896253571316101523878488361621649142795033563672674258693023772857515814152387523378399429531633955744430357479146155909103919871955147641274070727926620730819614730595086291042396508304792566059359813220720833863053148356546038264275941119241588602291076805581394919716001346254745562999525770563763361484680588427842049152870286496790864586134878934848039062837093690059656146273358713714739781220610915257309459261054622585664688706105294086913577160150910513933780403846414592991654134630049480720992928495160154968662994792631951971625155628212274330198873561504673005782196567294570608878509056206976072450552441545986938550705539788639684026993654985433006939086762738712245030953850086430706460784399286359769637125235823049868262202230986056170547217736138544153875542874852677758827072565588000843906167839072540065975437667228981706496142885092509805025432916460605939807079963693175409165380865145220169441481308164289982594045396772286638925768705754531778619159520268756792800008371428341135557383456745164058312017866487063740361222169210050833653185115855448953432859207383769898762485110074860149856312127602855309394637782731473285853034784204367616929685736927191491049589252957671049113115704428608633503616635839982147640012774366791948178237021116457332335636505717887658733172579371480221821163764530503376865466069220854280578657088802375056658683426924841496500569906730450383467862451671368110533185877990633288381439211113028014307220204956443965388949836472112188371588613356757536137133128395621781475731084411409321695423479191015967477733779782336361106502924034041251062394106042683192310126627259023883954810932432913815952514351059427663019680252599847115757402559591395387139918772371592030096330687672932561297923249506617503279212071340965779240725167366914524281282575738239993824097528181853450791928288321915031867513114245995300960626574199368627774733044379280603581386187188187975092756729362325856260349855064544091266670521321216100648840969473914037044705937431960242770835043552854289223772790970282349567562373811755901026522820018509237088833229507832648351002982019272067912360043903464589362812233419161148717990105089938174855174309971210341845525335409829419582791100832856867986016175845409190357507100599992401374098704074545571161929038340638094591928149536209200485596054337884185964122639954157588177468924673746199341912160955661294804270208777073695051226210868669674010420378775890398549589547691139015308932175362690022958848999615688380080181925484120965881447853075726465627988009324464373741264239774614879674769589475049545367959862164146872682636242884715376475335389898848896386522481872905828727206255304016349797132165078565222963033271116036888778192436980461775488127403457109418192037613337103683730999346484)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1829383149513114886618969313022485551115041272442164778302598161147206069588028443578207410384,1829383149513114886618969313022485551115041272442164778302599621480697532508298967780300003635,1829383149513114886618969313022487760752943816522355612548631877369549036025402073649227340143,27719138974301390230773085012451806751413207776983682186872982294184958321,1829383149513114886620846830673273320803403163984340081648662119712480544384201578251682945491,14986306760811437151198881862572621577601792481497558022880972960168882010161063331286428233603580,506646494494053142126191100149310325080015222561836371379449806710344491309567]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1252203292260840773690246069663345655393765102599234573322234034942800359456029649487013769824294324454943488436215219039858928953062210095878610142685996916249905767684576798554766631497256429664115854848909756897904485752622186629766595947050672217751037672221569603556266970741171713074885043137561176990368368407879709696500030935882393174469720514142505737035013279969492009145880056000373371547063533854570819569957849499796176533254063942307080457811975739423376468160396570758901647842988425408544098381063475676659917909113713004728065860242590828635888908390557164716732972250048562801359756904747648294925082645560074779418185962546353807990324885252128390846514673069231985248069237835525501129656694678858638732177479342925400863829181599057213252089925941562755177551739451361619154267868609551689809050768500721511746617593992326509577915962703479826690431333929338754722587765381320350285390177525250444470735381800696716055685104411278884444445373365492957201987536946644619757485708594788442803437561348053914283834831521931339999065314278314999368233798484010130693165343938143845960705993858103030963898481371036863833150434399559297829609035822184528766040741483382718268611130957194777088679286061674440814870965814555427543334204463257061457312745864969321884718339904449525272796268059242454889930411926360499836443650473370254572278143670222277234703194529052922287340060328112633521545202999096964766237940616375593859845768846536039398425072610998078734072964097290163238770398722331904018024378170587506685306345581541229315871757354520121168686767368312154023940171893517262707883425849655456296346878337641079479234077588995025696549807882340775889996377124706352237335604920671889504366081225582951117066647391004970066808594741117646015399980700877870644437254362081539879360750428834545715137399893913261686483105355987274529897003158298003381815408089083486986299761270317233624539250216129549104791864805102407590293858439771750145170468833434830840558047704197489333522137355789016376815241040747086472101072654330591458309269686039522932946085557283349734629261369040200287543390723835724582021737549670782271242678017879563894481434585078855317966805069393192312212398386355700464863331965198816604973935320293520941781156007969043317175691687477822943937977692750181072412164202802196048196193706523874215355703286883401449687236141521732655727065532885312499816075398317041517580817153869948907237237714841511772403910407924941067084974631842528423380348015855974059653077671984104374074637438507432887304559660174614118082514722344454002017841587521025427595380164528193519818741920367632396469480434928531678805133916874856190685289117647017861988890819357784664530738764168322946963186838518824823004641948730212)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1069691426925276478632840239659,7339757812997020541813314117411777417335147982276622680705401671814085177095186237031719505037563980488481324,124842764746381149905084830866573863236263757913744967900839139965259388674157194745322029,5159836853800137316764074809903,60127296004071592278534670742596236125819698538043610864264356112906930654409117105936003403160963571907945404976,60127296004071592278534670742596236125819698565010139549644280731742565618158977181593078769164070372464950090289,7339757812997020541812816915688516936506411064130422644099904738483768735608076218544754712938734986199145010,44461547699371888759146344299928116,60127296004071592278530609103845990543095569045230054558699252847527853063668781369664236073867438313379152894517,3723877189607710745351482022454,28559851264043978941092154455792184,28559851264043388645290591843031609,690804152540964207482535016561486507074960648919502945856848185341686410500859379131682186333385400534207620632910394,30506001942105612037752334098143803,4460688102808745235149595802857950492928088637,273224680303421667325338127563627118364420498540738436447266620455196807109182,45369000932761035087007671374515177179540736500183404451233497095129566727424171827946259409104583234361955309081012625054271,22124517204281469781004442167215627727972866626,41216391921714895419078755432700483,3288119874385482509203531799108,413056397037228952396911536364028418884662406555192020438098352709,76360514098550242663688637913522406742949360963377934796036605867119816911907528830207735468990520527189058886225,253903155390880393487528398829653039867,62275715339868768977339414839420044496422758440246152309873405,10128652130861633781119983740954731061139418483158948672103623254933974055274963372010066305603195202019891966,1307903432148383459146179812072900714461974467595703002796165169288071753122752636722855647999,60127296004071592278530609103845990543095569112624984712903888716068925873670186002242148922621968776548132690689,4697647407376458160430189508281545341243063991199684737567765181369640383262577433513425378883543230635416322,4697647407376458160430189629727993880195883869694488086199920950930504940095701496145802129071086817148771075,69180182227383500995509766994106048638012654680979303884862627089711720186359241012511476485609069316,4697647407376458160430189204717298849839331950512436167271267940185743944309974249622160501050229346430720773,4697651889600473181419116409634353933768937116529249821784484095865355124571745012747736082526048228105886470,573443287033259052786888330653967034327828049215363716015866082491891729155215994859859764081329336064775,69180182227383500995509766089480351471479877934330983504488346986039964986042334454249101423787744008,562241828791704651228011138623890462269686163019679208365616747045790409002162377855946018316878545525513,4697647407376458160430189508214846382419219776551703702520583081679538546151320332823340671399952363565456138,50420795537758411744181229870139967998411112560531354717166347,102052238062825338714268167713283300848436385192031986321365774,1110982025155952435174289677848158014010890548496144342506947323195110795614393634446305462539220643060495,43567457716127400073773138435021604,233962301555048275485264795305352403790,413056397037228952396911443801242279072360323473245863774737636251,1340496007769735236526474943087450765038797961894357982806343416477741853918966024021790006177,233962301564954213651295157563810945954,402582038136814802204466085,20991059121181031443975235750407600003177493653537913707014696362276609165764012100013833464087151025194064082960036208417711,4660951429520617016234467905614038197569526732304542838257606806577330019083166596244159787252182004252384178,8378056120748887199738572789361108284507157856296612411783485202502664461275298612029266044492723,68633169297403130429244628064388295726900059081555210495535776422610468587607009803734345109574097844,69453588567981377485908089661807391011260848228686130834910375086644442962801180093725594926002052053,69453588567981377485908089661807391011260848228686130834910375090633911841824802608603169023634545623,562241828791704651227525412101712967227739089541202664347222916482800625045726142992885478871468706208758,5003542599044059842362573062303781136034693464542323186613967226157739291082878078349662339620329425811810950963095772159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 239755607280044659300664153130150262662075222657843423197816912547389997169408548731008249131949282161570322245046994567967661422359827360685816753582661949116365107543660288807039142405910533247887254712679531151761270404662133703271215414977336098502448052157841054592557892235295479169877445532247501626109301122389890398997002452320751447593557535573121856702586912496448404940291346687578093316165074731603534992600359371816472530151129366100303291536793709202658850281896891219295945386864104323740629993392580977949432930508915658693161459720258761865049468290240110762361442120429871170633561313934267814065611734092539435200261485771571399246065984569925320606418222010096113428186490744564094393611492038526135898047949184856633959757318224934725737127122996460146690561861022431610941863778012177456182987168416916393253746956693149341510558059314547601246860780030316501795779589107580933333502977465977099520344900145311366314886148414245752885005935847382452568077324851241607379690778871208119148896007838196524159992566458657705199543676180282746166991911425214719818485709197085462949688530160442104848875274872171545255388278243915688828159338593784613108266494367745603050139839827296439675216342560586571137493739568525200579797740704443392184663544998936909129736310602350259446269515584523183320711052414424882826511342230549812686542400868961843588034425988174899501864295702751068234528281519677946682793383955121572318957750478928501968247684951306463266493401321082917804193119289560583618008902253476372440591110731808319932392993168922424419034383978678074984669697690603894324946057087001373370591447575470319241133021673515124827332965880228254108131674922766226816731755581505058100738673867697946966404973848144458329253958481492967764838336299448795317342112538883441385627991097786509789546497250868025712105976358300888353338726190633027919771870505372789361381582533053095123008233612621913230088788500438858146099932226684080230779340487310669991217067056203185550837259361080028993718017691770243585207268172221025083274075637273218760478600623687643096240697173585136535726578824195678278177477379395465892803517128278114488228968367521059242583208080875460351775395963024965893070552941929744247184647616495702311065685293483181959287297467320248547959155255602476995616000802929197694174960960936442983222664228010562514943678082774330578688667329040641275396611469680486982213088517064325748810395232097160872430041292581541484208805647376068565600535809315695171607140153630450318993450317063465765022518256134272483060648008518068222822596220318454351068602490380117089134377602154048899030935147733977368553978954040004514876710444469850961570349525670233864404651419357283422975181282963367022195326713640841212316809052759838167700949154312777500330284177561498747390233591669025107725940113390612600874479980187323496509242710875788258481252893382666554231346549498563295314572124650802089763318007310594328925760555503353971508823796089630812628276869122853560581556116891097468965091220143707416410031561266285764209454095821715277804)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [76360514098551063049621086864101762090024933686110526370651690361527052553112510956705045428571338619651262356600,68633035741174884183114231900348077823356346216128088984483891124762263356723594561780484706903628921,1022712924298767118163527577354386624771941978788332960314640113437588431419556116524154592379,1137858962162247144657345755005123354106277503944377324514614509161803547175263676603663776378801140898940,9761699073451293256860018289476191546177344842768894349836496835352163561948484185733236401962198345246153853,20991059121181031443955073126313659053696312317459637454188290597878608908618296853061772974403573651471888928214989456645246,169927165994025677518510837710452588360705579243437303578180714826945228112472387570007418472293088258388374548437248671985278079,9706655106667531540581358587988941459598227283028855112441274821899959479949757808370248300484194032437795968,9780047062379213828952904856638608241703717362682240108400877664760341011984589322228488894183718054407543938,38182514110632894596992761082790200914489562991035524122807994874379296097456736618157214431487759244518844636292,4697647407376458160430189629616818998529094853441817137211131764507115208710435638143680392382209498684693637,1191613656427159821394045201352074163351726665377062247678192190215594571322505695482287235768497633074310,312791155594304672538564698790217325891500309495069352561442590581194043674558377163803962421574160943851226188061831,38182514110632894596992761082790200914489562991035524122807994874379296097456736618157214431487759244518844636296,9101175951535637037496377816037299761988027187129389595205239690479208608846944519820724152541498765368990857,69453588567981377485908089661807391011260848228686130834821106762331437978456223904915962295207697547,9761699073451293256860018289476191546177344846060305248017858353526416128347450769009620769280434280635407500,1110982025155976882092804117509871987248245515058634514423867435806482452198160705305679154022144461085837,9101164750077562348947780615973290276398981132685989681253945577543172378761232616364975182573382781431291022,568963797548903444364559070509526147164248868689396783798854506607912163507269672390280794218479269026959,568963797548903444364559070509526147164248868689396783801778134423232213474954292770899362061359142509712,9706655106667531540581358587988941459598227283028855112441274823148822993791334818667071112071672976677903505,68633035741174884183106821206636889586849237673087532958381281845743662360625069276403978266606673042,315253780981599486013933140322870850241091194274550463127496467297100584165206042393615789343166535523240457262963859,2562385146628543877435922012489460333703155712184504883246861519522780559659729165351384266510123620321368004528099662996,12721086361304899881971718742664623189355500682473612347243432305719383235469612139641878952797305986666335622585109041413554138721131669,2562385146628543877435922012489460333703155712184836207526241026137417266219954883591732433901549352805157896242298199190,1193853401169337625604602643632642607629848310874296888232529011811565064939525063748594835715786700594327,82372691348105340613124203801764363360727641715030752239793357506788136307775192154519138145791691725743904103576,69453588567981377485908089661807391011260848228686130834821106768313450737318832973073268800500112537,79967838809712994360197269827388961146284808951962782112126076996768061521375129563100115954148451590410854309018,76360514098551063049621086864101762094548062171943190254384931963428923953630869732706629961362650494960368983195,26106473538725096240470956525585132620319309782436933790960517217204424423850876607646,50420795537760971200713110412242654960670614858603834521066655,30506001937269170763403694930828449,40242836246231324289216501672090842,50421923466458612353138603979643832894575234798980207980289316,69453588567981377485908089661807391011260848228701097343230289029113094217780644666515143695043501353,70000401249177130467149454425533058255529845114866252254117535848956817950618656418239849139284319533,3383758004528979628921699009622282256408146208388139214339667291905336,38182514110632894596992761082790200914489562991038814931006314959481576741106775878403562678710776589840495516987,2562385146628543877435922012489460333703155712185498761692267573308429604738219215309250289508825096961076202439016815936,233962301555048279027363921040614661441,413056397037228958608605836120908884579674640801155714993707294019,38182514110632894597135364046196670942021320801044269992375429274909969523738215810211199962253684810777544990052,4660951429520617016251875311698939870484760074928070328179897907410159257823835981205937835004937178592681317,38182514110632894597135364046196670942021320828010798677755353893745604487488075885868275328256791611334549675366,4660951429520617016251875493920487534892347994722054107656539913612228305879141523491757231314838747372166503,4660951429520617016251378109975679389656023156781870291574400974079842816336725962718973042906108184303345000,45367528243377438646952633233112394211831157839848431534698835859715289639327240348202447189489040655754964520553246917500265,610769278558225062052054149498531840588011590914529836375101369733182145507396767748626019302797601164838118726147435,38182514110632894597135364046196670942021320868444137062084631514293638090825973138054484047180107441414648995180,38182514110632894597131302407446425359297191375625643841014961878071964742999284706517345481714690015417732275565,78915691732630317074102782520027338158020503170051852198603234246268600472086268733426273915801442233829470346608,8478221260739914243915119487044765469269309750930373528915107101144705908591321786201903909150084,343799289900543046481366206226629252806389310340259773831582381272795936398728,25078692193833150134637101905082194129829985487876204936599184651242903023526278256405716716245965469238051274571274092174497629522206207]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5968063170000038740618257176476324979583304137114424566903595487382849642929571306213351062897565252355943017058638185842743624474440162066780739275299520530672028791477826434097192963262269229801959130340300571779358509103324560872962213883131712615332658630435358505044020884886187161903940547131859277638057337107873527838844724562549456731424642468683242212157015412536857561885690702903235785889569104023419203343586824261192391351531636513601788064966819158605417935209713504719258855080619433846570956307407351158950103030009006198423318417198675277275583564651185723065370150059055696601289738516103945651617834398968628645983878448434918360147976471902080999358761857992733388643439110420551948258596047645595163959478770262260012306932840603295637418771656424728558288931805264215654800355149554045941381617989204574025007298181903055971269243262346001368255739376826097568619189412146958143190195472220374859510910154745424718994367402923465887169624348504109288256529012176884802573983439756468828498341652700728699858962613474473650978650776230081893631275311001774338073397186175748627314954975611984143597268050401812522881962501618833494968998738314786376944806671619226772090325149380278858310340038657191674192062125238972088577569590615435403606884719291932893942142749802607326383596641232765369391899290098028642361076758922212827963539966192186775464464688037835630055306708706106736189244415215094665588529636615530044982522158776641681617408953722214118591455278525522460009350002196445720211526749261343909584079727007062069957599536138741055035958830653149601455201229768952141331016197122668501039872097017929285522617256667504464566549727086432994229389497793629702505509033386638543057646018960445526138583143726593570468907450291134674675241778227379546337530608759309566542648864688654200327006633448827338672483004602427139815903735136546099705143860966786979880519848664650203778046053090810223933430706910607406052962330896468607505620214166939344504762773032985958762266500990466293877257651455592423869817911978625141144339998390024348100665681270521064504137976598419444781901983089675937607311507484272782296006429591620334949023540958660638006730844089071003904685607499441825329419474996200292729062420685696850443553615477929188475924335893313712589176396588457556275900544666155892481536281074114879141543824478265968951893076407573821031955958420231292048058090645027120469502943229918058239669080119013174351962739812740451900330590995732280437364332213759737879027973141494238420160283597533924128651838679280738819359848503276413973005187837333083748568203429406326182424111018239540296236713224306074351377272198593941174578918141318966574602605178003887461691703666550474202902624108987693033613643088690714924596762853736680338227558429553010772189526288273313829641357259568301270799229481171675874739140613243050908860447682899933738364907545879070901510226844672630579748124374264278637668933345848709607940636996741295995311890033066917938888002378316811069763989493351151676770377234575327943175302619041042656156061530932992809690126012491934282741382952567004321201542137248)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [573443287033259052786888382521584350406383646289544652359538309393529592891454516763778677800880107003415,232139436981257224588140104,15577653234929713199536579652263501,5366550819054951217551245594017549268667311349223252729541303973586475001448903744186567027472984133974523187782930767439,4697654129345215404044088389609939079508913401212289473800279885295115840016495518320898909525484268192636496,4660951429520984187924476686548940440941426309372171553914597350999883263621334652034978761446671686524051025,4660951429520917422030829548999731201412157565754345583254475577632953637498963096143616563695615109247376981,573444107586085860275020107930397360981371097922244433840111702856101221882637127604700749568376263777878,38182514110634261729027946305826609275632222315413021902821967373458049190003271704892352081408732335384876392023,2562385146628709016069452782949949506627033356325630099429444091433728135747935515941927493742839069733475351103950397016,4697654129345215404044088389609932749006308241809885597444290817214506037380910756532898144693065424316767833,4660951429520783902469231362668449959016831313656197425697973584490089690653926027941419263752179452261539419,568963797548923816219388645950594498705452338165359155061149960761873162788794685664133109167491721043549,4697654129345215395891468392893086362423898823335552645937214683971865219496184886431679643597330750927642206,1137858962062065713847363711226755071996927212547930599176345453256842242656217091788478604932659252665964,568963797548903444366684146235758853736661154744452714736606989947462181144817724733818899934616848801410,8478221260739914243909691732861766272608829861008091283234484405593857922621002351569057815305870,568963797548903444366744706408483090078215196494626906742451657171242274854509123530698954363417103802048,573444107586085863756282762773572348804984600173846503087469058853857675266500816244247499864200823545589,8478221260739914243891599218918435617073896894600483797632410968867258816197703470152041285918500,69453588567981377485908089661807391011261250012302903039512941594799932999477044312726961841730854835,124835843217631886636038397538169873948148144306106956328330149432423296677387513442181066,70273907754914997984710519311004881209506122270206740307633314126314842056432589999259333839449857995,315253780981599486013933140331823154297085613263135527537578285156130327266381080115872855882061475002092902991110093,9321351818670784063669972988570822909533549417583445079175942499856555583628300784560669069387497775734824911,315254232085266466592829313562231700641552403726714603930592734340141963779710104716273355424349498003689369917038552,38483182627596004222757498492331305489961850120223043874586316026838244250843753801385104398195603830182055616511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 48128566149003752739803221738745182630516409390788946066754767329116434032173231923442294461671304610401846317930287341730849159180077739280937941700666494609528882655336760465231002102457918972010489243748425615633409800480996682115971768765190415337422561498577752021796660383053233187732201617170958602398257749231813129674499038329171190005917888999767344613128488632882349627758453851999407439845663252825057108972681056024716918209463305625630548493893617452381368086064141145798892232342234725927235484099510568133339713666663000182184515840385246942253404586932089486869187026198430791950590549263561676119508604733525304617936992441992194177224957163157811276242701560970279505252059144662679112872451678770222133067734811271385111903956105988573817766332103597744167748127978618997980641318484609189591224965543073118064027844747529739832191602332632626336607778158687455492170589781325834251474476238346781950578090541175413996027620686681843397822042764193625933780635308785716514980672125289938312479771157440589516492080239637938836196401510336667443049878828769990685876673281720718779149640879589913368626107049828640309429894117220848743869353876571391021018015168730369653865125195107226735940167418566249778899780587355029973207531289698445693343163109087837462993402772981981147595001185401037077207877196922663343826178170666903594616473733512756546162860068993749876463028298426045776886140681842056600635456978701080108603826458044012764926885819349661554758305432621233577561268955215979546418514861129868045721447266713518371594285546293678828793851882892975487717168598465281938974464527060449021417750633546586233318080095280829860022622841291398064914472319251442409158765097126407877006842633383833846437326833342871803399652644777938883270169934840671368909502627033664284547522613522145667204569707390747676691636688233388769492076185966435389026177190697663188853869138295784319112349655425341175107586805092181720359585080414625461455708765092153215132919210383940215781640271440532924879551168413557916035862791511979979594828050091761985287351473779515162112422604044477377203760390916495662139135544589226268990584637712304479840405110722748679351913312589136264125619421731026119328787969269591230659873616361365528538955981810457789046362134688564929322169631952749670337019078327030451603023695936463399861246192685626096410464565728560865036406927573385199880384789299194133810804069275560956677413405408016307530973765176547313191525888871246354801670770751331645831698588020127372720177514601256364049040292122209996214856561011864949292630151634087655415031291477021763980458649240543530023494713666352287073675472579262454579684492080964707994501409409727438672291899994761641230985326745192463102508053867721825856700496082231756402626729160693649765871565810846144356800917792950049452936045567329214950553669599010561827637492761293887741458981190038896144900252862378771133414705534025888310161263433745170195189960838459729463398145103780908852)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1034939118742665312974275494542828068304968598912449640554503142510082118860282040799667003683,4660951429520617016244415584665937853205983779956322648347297402679895545142402281303976228055318141838926134,69453588567981377485974802188802201071121447816252998372188980272869163696556221698847158936077967807,69453588567981377485974802188802201071121447816252998372188980272867784492703173385258330522990518782,69453588567981377485908089661807391011260848228701097343230289029114716850172690349317905037045899775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 29316083185623622387922339495082977438608776683719468129141828704416893206711031021003256985073421693565949351608350631035375623265757803714296399515604328360415149749745267986435525463171719559298288203137786381909224309088035522863396742493779069692673927575767118446026378976940337744907406272258611975689679960602939746266189410922178009275706880888252291395430041025225139693995145395995179829005170424158991958665914844939642971354970006893043385472029612702157066479944661590794717199366180447360398518802491076851229923754517127782433047155971102534312789256087646665627392018926615466916752882199013790815017868455473383383168119689880579541210365313097875507167864517831063572018504571337302330509273725488013207610218068855660359939942798164084896802565555448974519755119128977471115703520620094217803068808417606151934699110533567304904350228310972388165211632059269439341803503919256517245871980996508301315016420558509037301849746914738542274718051079825835954672386142681583869508587698429936341486852015676548931801371287379197089310233462090693890292057273473401472786249929589664319296311898180585838366337943009840182465295419799942406614603021916033477047961799401295719658952858139130776800182268774976348036962948815816845625783324141960226689278588410011587802082871113930175546802291989982914824469770811051098686512652104844388988232068175928586443463927201028707354028679137310548957524507697962165066344523484126329869098330044692452222967000823166090344266440837340499855584301876228025735490883245523791280367804348231654252540620585787853820801062885736769237377503821240145206415988776401124049306740439077818931196113475422019645587011801534611350690904573662638863858795868831073772327934272939621235285409331719238432834399929442184281787553749861539170643071743692074346050193154774212369894230426185288218716944996781920949049337168177390994180823739361394387207442040144440670265760864853990363333940185227854661317291400871130079004861128678049371229981945659794889227515543406139129045815803546335854754854915920521700788399730489054497293959637485662561938383790003661803302965668518437313224156551680622481808949362062948896771825756200599579727147623269776263189362179095219424164404178396715024361095693352738783772028349730500421370421316485833990647784796464780802322380188540626664899640622919531957682722222154701860102691003645561462307019232195050466900637505448661130831734110810352592965405362365077201866523021999238741650462194798702113251082955984894401243349062299319238641661146415652961265704799312302972334646730050672097507586097468801925065219073138544770096163541363709389799223038205343142317355739790145644563263775666476803256752879884326361743570786109531205728861994123461331623837184674655876039546004042620806837024338014834230337130481695030677531774894218273442278334335854491978200992198957437508861232563279696887934459180981957012122745077138767576171038)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [126335341643391761837680114079935066931758862171929887763000802558958674690471353114534446]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 47 s9 8704 (Replay.Compact.unpack 47 8704 42235779552388681082878446559958469532249539928353403131381952417348022057188882047795740713122050534158100951094114050155483108366792925598576298851652162098648717337339016220128820759347243966142265130917798603728154493530369889448987782722584768518164136)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059034764256735894276253370889638540327097621815457995612989798889029640 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8750
  rw [show get s10 8750 = 32570059034764256735894276253370889638540327097621815457995612989798889029640 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059034764256735894276253370889638540327097621815457995612989798889029640)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b16 : f 16 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059034764256735894276253370889638540327097621815457995612989798889029640 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059034764256735894276253370889638540327097621815457995612989798889029640 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=33 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b16,b20,b22,b38,b48,b49,b60,b61,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4 := by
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
  have b16 : total t p u 16 = true := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b12 b13 b16 b20 b22 b38 b48 b49 b60 b61 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127
