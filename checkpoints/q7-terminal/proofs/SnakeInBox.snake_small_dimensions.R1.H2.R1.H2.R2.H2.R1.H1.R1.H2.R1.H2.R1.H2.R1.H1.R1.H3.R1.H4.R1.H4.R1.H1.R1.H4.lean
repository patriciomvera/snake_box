import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4227333))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021))) (.fork (.fork (leaf 4374789) (leaf 12644987756547)) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 31338833059849))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (leaf 4342031))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 17044108140551)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846101)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292363247137775041065943048) (leaf 4260121))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (.fork (leaf 4374811) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870927) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 18143888220177))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 57727112224777))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (leaf 4374825))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4243755)) (.fork (leaf 4292907) (leaf 4374827))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 35737416605737) (leaf 26941055115281))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (leaf 30239992635415))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (leaf 4210999))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576050203)) (.fork (leaf 32439015923739) (leaf 35738222026797))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705591) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (leaf 4227397)))) (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 47834057990151) (leaf 807196751205662003570263212038))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 4391239)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4342089) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209981051255601953849414) (leaf 4211023))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 50033618231379)) (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603))) (.fork (.fork (leaf 4391251) (leaf 51132995624981)) (.fork (leaf 51133264076821) (leaf 117105840857173))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327135043605) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 851768033450251791294591041608) (leaf 4276569))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)) (.fork (leaf 4391261) (leaf 69825364451407))) (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 4366867) (leaf 124801751228515))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 64328209031237))) (.fork (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (leaf 57731273482279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243881)) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (leaf 70927023743087))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 64329148555347) (leaf 67627683438643))) (.fork (.fork (leaf 64329148440629) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 64328208916533))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4325749)) (.fork (leaf 69826975260727) (leaf 69826975031351))) (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (leaf 4391293))) (.fork (.fork (leaf 70927023595583) (leaf 69827243663423)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023743041))) (.fork (.fork (leaf 70926889525313) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311895646339))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4538757) (leaf 4571525))) (.fork (.fork (leaf 78624276406403) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (.fork (leaf 4407687) (leaf 110510650499207)) (.fork (leaf 110510650499205) (leaf 970595771292620742025836265480))) (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113811198713999))) (.fork (.fork (leaf 131405532487823) (leaf 88520417992841)) (.fork (leaf 88520417976457) (leaf 88520417943569)))) (.fork (.fork (.fork (leaf 97317584773137) (leaf 114909770817553)) (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433))) (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4571537))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416693764227) (leaf 117110136283269))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 4473237)) (.fork (leaf 1005271996146404661023355322390) (leaf 4407703)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506572230805) (leaf 123705863954577))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 100617059360903))) (.fork (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (leaf 4456871))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555175) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 103915728511021)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 136905640845493)) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (.fork (leaf 136905775063223) (leaf 106115288719541)) (.fork (leaf 136901614297269) (leaf 136902151184567))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 106115557187757) (leaf 139100906021037)) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 105015911309487) (leaf 105015642808479))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4489663) (leaf 106115691389089))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 125908377215173))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (leaf 4473285))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 110514274869385))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4587977)))) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 4489679))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (.fork (leaf 123709085524113) (leaf 133605361361107)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)))) (.fork (.fork (.fork (leaf 4473301) (leaf 4587989)) (.fork (leaf 135804653068487) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 123709622509769) (leaf 136904298930391))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 1183547452574598831010953281630) (leaf 4456927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 123710025212065)) (.fork (leaf 141302345490593) (leaf 123709890961569))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (.fork (leaf 135805324288227) (leaf 135805726941411)) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4456935)) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (.fork (leaf 131407411962059) (leaf 139104127639725)) (.fork (leaf 139104127590573) (leaf 131407411798191))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 4530727)) (.fork (leaf 138005287166179) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320629) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (leaf 4456951))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775554745) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163835) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751841))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 1089541))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1318945)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1925227))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13825064971) (leaf 14228217940)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 117657408552976) (leaf 138548129792016)) (.fork (leaf 10201751576) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 16912638076) (leaf 10200834072))))) :=
  ⟨⟨⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 138548666662936) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12215148598))))) :=
  ⟨⟨⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659))) (.fork (.fork (leaf 14228414548) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 138550143057966))))) :=
  ⟨⟨⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 113261912113206) (leaf 138550679928886)) (.fork (leaf 12885450816) (leaf 13087801408))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13825065027)))) (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (leaf 138551887888456))) (.fork (.fork (leaf 138552290541646) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))))) :=
  ⟨⟨⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 3022859)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3530763) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4136971) (leaf 4137099))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 59 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20737818640))) (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22348431376) (leaf 22482649104)))) (.fork (.fork (.fork (leaf 22885302288) (leaf 24764350480)) (.fork (leaf 28925100048) (leaf 30133059600))) (.fork (.fork (leaf 30669930512) (leaf 32280543248)) (.fork (leaf 33891155984) (leaf 34159591440))))) :=
  ⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 3580051) (leaf 18321965080))) (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20737884184) (leaf 20872101912)))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 23019585560) (leaf 24764416024))) (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (leaf 30669996056))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 42 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280608792) (.fork (leaf 33891221528) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 3022883) (leaf 3285027))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))))) :=
  ⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4137123)) (.fork (leaf 18322145326) (leaf 18859016238))) (.fork (.fork (leaf 21543370798) (leaf 26912079918)) (.fork (leaf 29327999022) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33891401774)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 24764645428) (leaf 25569951796))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912129076) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33891450932) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (leaf 32280854582))))) :=
  ⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 17516986432)) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 21543518272) (leaf 22348824640)))) (.fork (.fork (.fork (leaf 23019913280) (leaf 24764743744)) (.fork (leaf 26912227392) (leaf 28925493312))) (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30670323776) (leaf 31072976960))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280936512) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2728003))) (.fork (.fork (leaf 3022915) (leaf 3530819)) (.fork (leaf 3530947) (leaf 3579971))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940547))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169795) (leaf 18322358344)))) (.fork (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 24764809288) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (leaf 33891614792))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160050248) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25570164814) (leaf 26912342094)))) (.fork (.fork (.fork (leaf 30133567566) (leaf 33891663950)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 25570213972)) (.fork (leaf 26912391252) (leaf 28925657172))))) :=
  ⟨⟨⟨(endpointC h 35 0 61 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 33891713108) (leaf 19933085782))) (.fork (.fork (leaf 21543698518) (leaf 30133633110)) (.fork (leaf 18322784380) (leaf 18859655292)))) (.fork (.fork (.fork (leaf 19933397116) (leaf 21544009852)) (.fork (leaf 24765235324) (leaf 26912718972))) (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 30670815356) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37933755179011) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021))) (.fork (.fork (leaf 4374789) (leaf 12644987756547)) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 31338833059849))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (leaf 4342031))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293))))) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 17044108140551)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846101)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292363247137775041065943048) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (.fork (leaf 4374811) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870927) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 57727112224777))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4243755)) (.fork (leaf 4292907) (leaf 4374827))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (leaf 30239992635415))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (leaf 4210999))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576050203)) (.fork (leaf 32439015923739) (leaf 35738222026797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705591) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (leaf 4227397)))) (.fork (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 47834057990151) (leaf 807196751205662003570263212038))))) (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 4391239)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4342089) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209981051255601953849414) (leaf 4211023))))) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 50033618231379)) (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603))) (.fork (.fork (leaf 4391251) (leaf 51132995624981)) (.fork (leaf 51133264076821) (leaf 117105840857173)))))) (.fork (.fork (.fork (.fork (leaf 64327135043605) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 851768033450251791294591041608) (leaf 4276569))))) (.fork (.fork (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)) (.fork (leaf 4391261) (leaf 69825364451407))) (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 4366867) (leaf 124801751228515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (.fork (leaf 4391267) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 64328209031237))) (.fork (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708)) (.fork (leaf 4358501) (leaf 57731273482279))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243881)) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (leaf 70927023743087))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 64329148555347) (leaf 67627683438643))) (.fork (.fork (leaf 64329148440629) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4325749)) (.fork (leaf 69826975260727) (leaf 69826975031351))) (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (leaf 4391293))) (.fork (.fork (leaf 70927023595583) (leaf 69827243663423)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023743041))) (.fork (.fork (leaf 70926889525313) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311895646339)))))) (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4538757) (leaf 4571525))) (.fork (.fork (leaf 78624276406403) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (.fork (leaf 4407687) (leaf 110510650499207)) (.fork (leaf 110510650499205) (leaf 970595771292620742025836265480))) (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113811198713999))) (.fork (.fork (leaf 131405532487823) (leaf 88520417992841)) (.fork (leaf 88520417976457) (leaf 88520417943569)))) (.fork (.fork (.fork (leaf 97317584773137) (leaf 114909770817553)) (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433))) (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4571537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416693764227) (leaf 117110136283269))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 4473237)) (.fork (leaf 1005271996146404661023355322390) (leaf 4407703)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506572230805) (leaf 123705863954577))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 100617059360903))) (.fork (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4555175) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 103915728511021)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 136905640845493)) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (.fork (leaf 136905775063223) (leaf 106115288719541)) (.fork (leaf 136901614297269) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 106115557187757) (leaf 139100906021037)) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 105015911309487) (leaf 105015642808479)))))) (.fork (.fork (.fork (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4489663) (leaf 106115691389089))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (leaf 4473285))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 119311441666247) (leaf 110514274869385))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4587977)))) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (leaf 4489679))))) (.fork (.fork (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (.fork (leaf 123709085524113) (leaf 133605361361107)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)))) (.fork (.fork (.fork (leaf 4473301) (leaf 4587989)) (.fork (leaf 135804653068487) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 1183547452574598831010953281630) (leaf 4456927))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 123710025212065)) (.fork (leaf 141302345490593) (leaf 123709890961569))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))) (.fork (.fork (leaf 135805324288227) (leaf 135805726941411)) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4456935)) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (.fork (leaf 131407411962059) (leaf 139104127639725)) (.fork (leaf 139104127590573) (leaf 131407411798191))))) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 4530727)) (.fork (leaf 138005287166179) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320629) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (leaf 4456951)))))) (.fork (.fork (.fork (.fork (leaf 136905775554745) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163835) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751841))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 1089541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1318945)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13825064971) (leaf 14228217940)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 117657408552976) (leaf 138548129792016)) (.fork (leaf 10201751576) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 16912638076) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 138548666662936) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659))) (.fork (.fork (leaf 14228414548) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 138550143057966))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 113261912113206) (leaf 138550679928886)) (.fork (leaf 12885450816) (leaf 13087801408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13825065027)))) (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (leaf 138551887888456))) (.fork (.fork (leaf 138552290541646) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))))) (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 3022859)) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (.fork (leaf 3530763) (leaf 3530891)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4136971) (leaf 4137099)))))) (.fork (.fork (.fork (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20737818640))) (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22348431376) (leaf 22482649104)))) (.fork (.fork (.fork (leaf 22885302288) (leaf 24764350480)) (.fork (leaf 28925100048) (leaf 30133059600))) (.fork (.fork (leaf 30669930512) (leaf 32280543248)) (.fork (leaf 33891155984) (leaf 34159591440))))) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 3580051) (leaf 18321965080))) (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20737884184) (leaf 20872101912)))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22348496920)) (.fork (leaf 23019585560) (leaf 24764416024))) (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (leaf 30669996056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32280608792) (.fork (leaf 33891221528) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 3022883) (leaf 3285027))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))))) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4137123)) (.fork (leaf 18322145326) (leaf 18859016238))) (.fork (.fork (leaf 21543370798) (leaf 26912079918)) (.fork (leaf 29327999022) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33891401774)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 24764645428) (leaf 25569951796)))))) (.fork (.fork (.fork (.fork (leaf 26912129076) (.fork (leaf 28925394996) (leaf 30133354548))) (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33891450932) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (leaf 32280854582))))) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 17516986432)) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 21543518272) (leaf 22348824640)))) (.fork (.fork (.fork (leaf 23019913280) (leaf 24764743744)) (.fork (leaf 26912227392) (leaf 28925493312))) (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30670323776) (leaf 31072976960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280936512) (.fork (leaf 33891549248) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2728003))) (.fork (.fork (leaf 3022915) (leaf 3530819)) (.fork (leaf 3530947) (leaf 3579971))))) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940547))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169795) (leaf 18322358344)))) (.fork (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 24764809288) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 29328212040)) (.fork (leaf 30133518408) (leaf 33891614792)))))) (.fork (.fork (.fork (.fork (leaf 34160050248) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25570164814) (leaf 26912342094)))) (.fork (.fork (.fork (leaf 30133567566) (leaf 33891663950)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 25570213972)) (.fork (leaf 26912391252) (leaf 28925657172))))) (.fork (.fork (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 33891713108) (leaf 19933085782))) (.fork (.fork (leaf 21543698518) (leaf 30133633110)) (.fork (leaf 18322784380) (leaf 18859655292)))) (.fork (.fork (.fork (leaf 19933397116) (leaf 21544009852)) (.fork (leaf 24765235324) (leaf 26912718972))) (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 30670815356) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,3644650234838872628229737811970,204715715923834479875035254791665913874,2795589178279578608743152335584827031729545696354209435676,43567507215594198805125342282715166,42512821916204311943080085215842336,32886730854116157514563312765433374896712696565796,22717804196366732980586534314741801,204715716399240931661029344854877540395,43567269502090665129625028923592749,186104251986542214742670987781759832110,3169205089899514502266808700975,204715715240452891677689824394535899186,145237708851,3644650234838908665822849798198,147387617337,42269670743487100654289191162679355,146314006591,139865002048,3347527697054309484932488564801,146311647300,3644632100508856551023087980617,15578396065443909484708332898619467,101030090274871637800221066389944143948,3288099320137791868688260272205,3288099321908733349556975439950,3268289863133344097525284802639,232140323415797669238149201,47375869029320258097234,3169281252668872079474821173341,26611640623527778859129845882032228,25962752021863400093065534578921577,24015492156778941549673108508282987,26936109646286007343011323707789437,43162096766047774152942870219264128,751328401830199965595201289394025873053751355124289666,43242750948432238402841872903016582,180786690857339584946068513693184037005,29856964834787578064664690595205262,2911758290802637286683556647067,29856974723800044570451421764784288,123848179033844748481815650737475724106473866056598104395798191396084473158593547926278306,15118059920946299196830490503289810206002530436495129166260845323987936459125744242852,180786691213871151963536491380830638245,34888101785837554388561591848636582,34887794776707811614253449079099560,22068687848796335998934887491473579,122047429718497046194311240301905140033911867412656,61511720326235062615550227403403562253731711672468476702162864278429012153,44542568424457712653901311507501243,206045106198739534249954757431967027392,41945152189828673927506035142103233,566724053073785133710684337364150783881271860461305967817854084449481372990253758774231383465538654343363,999813279286761791826310117152228161210990778504024262,60628296793845870450758578653032102995817969724030667223102061177782702280,26936109663212001835288658740383950,380176407275923842260080016913644009504578146004177105,60186585027656095501287528457797498633178161532790317400379457480317767891,25962752096817538833002882751959254,42837340469862738669863241236418779,5189572799381311270169442848989,43486615319706200879726026239840481,60517868852302042563084396739186795854895814763454495955027258643060134118,60959580618496638645480221114372525483852685737673400694557660193383289063,45434994447018386152554990564085993,138791325930,138792374507,138790015212,138790801645,138791981294,138792112367,138793685232,41944676733798531495709248820711665,41944914447302065171209562179834098,139867361523,139865526517,139865788662,42269195287456958222492404841287927,5159862238438462143571863867640,145236922618,145238757627,59744873261456678285966929902660643737904227775592857744041258077136392444,59744873261461499418891704082611769004221290558571412660849055929994612989,60186585027651274368362754277846373366861098749811762483571659627459547390,44218049870799285927118155486925055,140937826561,140938350850,140939399427,140939923716,42593713841115384949275560861864197,142011306246,142014451975,42918707850803954107855503203832072,143085310217,143086883082,143085048075,143084982541,143085179150,143086752015,143087014160,143087407377,43242988661935772078342186262139154,144159969555,144159576341,144160362775,5318318563466990818758951768344,147385389337,147386437914,147386044699,147385913628,147384340765,148457951518,148459786527,148458934560,61070008560040466533154403028217832624774840698249571962632462728105857313,149534314786,150607008036,150605435173,61953432092429658697946051778589291882688582646687381441693265828752167207,61953432092434479830870825958540417149005645429665936358501063681610387752,41864200768830801872999792976761129,42269848960903835281478738002481450,42594367514562262008261894023057707,43243404621879115461828206064210220,43567923175537542188611362084786477,127616597381139409817474135336864092462,42270086674409139736314939791773999,43162037289307330768059620097659184,42269611266746657269405941041074481,43567685481380364176538565123379506,43163225779453746131677400647471411,45191149885203199064922868645237044,45515668438861625791706024665813301,43893095480028267547037878207058230,44136959851301934857934275641282871,25963197756440607443559670334099768,5473278949266733162955418372746427083060879020031939092849976101081401,3288099321908733349558587887930,5446319002598748818643737406901477681515534995181806972689206144700731,2931578632419250345192301826364,220665883797424726302504623100560576829,2931520601028285667213412929854,37159692081219339868212979138924863,3169281252668908119266956415296,3169281252668872081673844429121,4417277155666058993050818908482,3763492480381300689683561189699,3644650234838872628229737812292,2674044787859293618926168248645,4516285764802221305012859179334,4516285765982939033117443494215,4516285765982939033116906623304,3307908780684068547398021353801,216680227991626147811965585191812043082,2733473164185317259833700913483,4991683760158784831759117455692,4991683760158820860556136419661,2931567749578026538715247284558,2931509719957967308410813944143,3248480404358026903089242706256,3248480404358026903088705835345,41216362200272439403626001102967122,5031297842006212819711761977683,3882383085170482968103345066324,4991675297235325671585865273685,4991683760158820886948710453590,4991683760158820886944415486295,4991683760158820886948711502168,4516285765982812925730270482777,4516285765982939033117445460314,4575694797429831507103957061979,4516266421989107470946063880540,215350837716757361801984392577199214941,3288099321908733349558586052958,3288099321908679299764377227615,3684259481425906158219733635424,4753999269073820613670764810593,4575714142308998702819847901538,4971874301383395579727426818403,3446574990340905884941785370980,4734189810298395324043813130597,3406956073380423191238185062758,4437086614293820249297305211239,3169281252668908119269104423272,3644650234838908665829293298025,3644650234838908665829292249450,3307908780684086572791647113579,2674006099871630507778622296428,2931567749577900431328611144045,2931567749578026538715785073006,2931567749578026538715784155503,2931567748397308810611199840624,3248480403177309174984658391410,4476666848432160529054062219635,3644649025913053013600563106165,26936159182022499016046890506031478,36348613544294680262278551577203063,29856974740725743986881171750916472,25962722369331634563314672255537529,41216391921713714539212265485668730,24015492193046716318264766279848315,40891843652658051479112226904379772,40891873368057206489992163032306045,40891873368057206489992155247579518,25962752096817538851015082238054783,40891873363220765035519318435795328,4549711394572603867728902718383357571207631234,35374939035030261663501614721929604,354244615838900883189965544579389297030,2896650335649181557428597256690425469669768,29856964820279730287409215859888521,4516285765982939033100798300554,265862476172014914599450145013847560587,227315350527319094987707837512105595276,24015403025096113002293316307947918,34238985495089327314007140776120720,1481023850745019859579198114395175669469586,29856974740725743986881163159966101,36997412993724048735567014506140059,285800814810790392743513773946933842334,30830530399283615249872336041447840,37484250257423127868046414793085345,3479275619725248328983523385117586881175982499,212690516020836410021178806148493480356,212690516020761455292052988652118086053,38944762012252443301271329315492262,495762602817472314940436834504749772315580835127660530984407377695725088706983,2874757946501646635585979363391870945530280,4061289051753306951034853862472167998907590953488076655456960674685837668873703849,496667007335196893482997613158323681853127554378419594246535595482742730822058,495762823700354856037813686184038004796179602627020130961120668859478968668588,868893098436704487309668820865621686774271911361405482066250109358,123847450481130780971453870700079864535374760066968928347284987091879783157925495342141872,507522515701195286803957393002888173214371615440823397125234743983484586725810,285799435537612702230394078295844393395,37484091789007808107531414598554036,25962752094399687139712835882324405,29856974723800044570451414247575991,101033011466776199589308067765889012153,40891873363221060489695665292317114,30830530399283615249887734573470139,372204367015233805325378681560091398589,40891873368057206742228927343399358,212686865177187307444816908431369081280,26611383109028836191610010159288770,66696020751470984733766391730077383561898155393595328294097351,29856974723800044084053858399326665,2236892296529180387568663326149986446466329635487536120389745482025331553148627471562670641610,40891873368057206489985562741313995,2373973971095440015683280530711015258198477,11106778459664890910575025910906120530865951189,119642852593410636267825210153010729434,409775834147904699269513048914606411754279503110650131092060246511,47488328944496755764921765387706532944069056822828144794969913749100564980,216859037518568360832124818089503896717148967995127152688358417121491773210365212719059455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9737006350413599409869296657012180637894419582553143053910541697326780550970434028778590397803567171869725285728085719260102282030921876884940850216055307150229781067403516512457779813145774851266616870742998222492864474102129466711796588807408393796271511016090121653994085870253850233928869378219522918200781458339314305966295464484808827166525309188573961898927388634680052167236079394239396821389076562836378508000929167060713718175093912275720416326450579433014071788411873655422819728480302049386651974957350524993714674534019779588931524681162809265152195347240905564313207553613000475693174556015877049713814946450285133049604553091667597589384702322968960960932015759701788912363356738648731665638297944319693082871490829176765810982736808574238609438784595374743780262333138493031903579128472454483297094801646625106103198391860809510510152219055130916082265954251029862798980650390497206279503538093123801142279126754030136631631152264237575874059378358084020011488157685129792226850172857415411150567243632974429298673226347927688302381833777060431337883035564560929636539444684679447190826808180285186978465792401680188454996315256562639994220799426887451655053541651861603499767552843679563621738091625520099936896718512065023216205599627340021736305984859494833009688668559675406062643325469877371641800103872462323083801293428377530279317258555070855596750832158970039061064414244061096395295346517646287079720900362520087003741519787152236647493823265771360505253875721529732232534770299635198028007768977275378666347961180534526230697875503117843207817410647703198787455771481310410177193933402656856494172937048063468509362298596789603939856226683204243138358893536607450210619078790255638386602247308618781182831414679564958890898267781340097120938437760429132343183579596051270532428629667512351810609847636282940313282887488419731739979461751244971558313274446495950122784594061263288890622441645372941693044232929371147667304717334028908429552046624315677189611882583802230217460371431855501577632487896095366710259272640238416685607413940951112978053387906182554708355089714337267727526973561725018915888750319671917073196796800542456614589161631721663941536151106208855093776226927630029182740496424873647887142063523999231595905960666119987360340432305189627188778270215689759085070243375272130249623047722895403254164736683187375502637980859482466023643393501694628941908270149881444032269931493687858586702284855730085861102917996801090815752072125523537346516686692843369119432725504287879647784711615949545906998442684939446473293809505168383054037357184274563764453296905178265908011232087638969052880695261689757463043523669698771939510747624036398740474681430289053885202480738449245887309164241231401632572176727458638544938773765485442668400342488788734296805788455890999583034819352773845655188038128913210599090791412374479795843343989851827168102018499121718999961462728956894275300191158873793626137762000512737176425196458411866181265428893749961537320655990948136443525699780223383902192957938513322632757869002882504606526169247421565159455473120572833150588234974346261481761201205083317643521378205934294251347857637119811130685410427725232182063592159948386737347115773056365549971878923071549978460882332761272836068896292006955653500429168355644335261389068924450732038146632384969896071057577442231428400233419193347113269237072509435161165220433458783788887530119059300030033683879071246310503870625470063416263347175846477560960705539403466283569730140690335245462279628155622789817561206596795259251557540810506583362874035004924721369283283205275410338321231730939265389875255128170762308058911460257227562369087963272544040193251141344978616968089692234804462917524515608907969011255715476917279004580988574447642521530602730100252755479994434842932289101225011107334133459327043268902243160907517883593560980987383051809648592490886186173667371478641478973644062450339077850382434840390033667005679267436307317094354567251527184135665161998266689258458742304752825527256878260486772413533592775837804294303218585248563689380000806910161689294072157282772499271690330224704226278)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3644777174263631538332431290911,26286993318060046824709804441834024,41216362206317068501699146976498251,123847146872398416283914334075667067050700953192820076769778027473790463723763762271130220,993845963730392202492330809936374427959917805433885310,4516285765982921018718397141818,40891873368057206489992157663499067,3288099320875715681430851162943,43486476661956663344217073532375872,227088549579524045255756964071402479042168935364706697220632734079473898591042,41216391921715633288841700593537860,372204042546194121397460360335843201862,372203474559489802933572223882201469771,265862476172013705378482625205320029004,751327671079381300143742187551609514912241527158018893,180786690887019922300633359198328099663,40891873368057206490011954241606482,353595011675925481313622101479824364371,2931567749430452586125570872152,285803329839493228493781202322612228954,36348613544294680244259755021210459,45191318289781158529746954191278941,26449272401930183902095359579624287,41216391921713714629284258033079136,36348613544294532688325962169226082,40891873363221060201438896029602660,40891873363221060363568482614940517,40891873363216485354801648857944934,40891873363220765053538114991788904,41964343434077515671559410883274785456876090745899158254309677809013166954,2814900155290158374912647394560452309619563,40891873363220617479517355325952877,30830520495764334128664042811560814,40891804032532165086738498650346351,38944762012252443247225932884710256,446096283949101959950209907,1030085803425866628615685378934,11683460271360928952060639893885817,26530045435023261973509337843340154,285800814662233956823978124278783775611,354245183993966258135752028319805182845,2814898825899734948486219871193763530478462,236968727547448260767086522290024252662352056466834517009813836675,289791500574969112473386972039515607940,2814900155290158316873581431276759979201413,495762381638058333681368896945481495778908012613949624104161536409393624814471,79197344648,337644682622696886934710375181049500556,25962128096455789640779783964758926,285803329829580036330057194135986017168,269415772397458143863466829732639541073837354066744210,121319087369427989526499044688662689905019254313876,186104251986539796595883853344057594774,9345965998061248061374536338015456198924974070981465692930173747415329552066103059151868831830937,24015403000916416018380011912565658,3169205089899388377286107468700,29856945013239101721331419108086685,22068687852419423748623281525494687,1860309398155460978735161049672929108313447918507677263631423357470961588747998112,9345965998061248061374536338015456198924974070981831068339506473144880473274282165935579833930657,24016086405474498940258565040116643,24015403015424706445376282910921636,24014927634359181999515119844037542,25962752021862366931282223063634857,212690516020836410021160769758677701546,1140864989997710944992008830324152368032833748899149300340393937253600537837810781445884580782,24014917718748576448615305640973231,196739779833647096794409754901029819313,353584951580955029456525739244800512947,24014927625896258540359344638301109,29856974723800339790473561267016630,25963197680277837977869680838185912,350936555684355638941192705867319153594,24989711416483701102559725712348092,40891873368057206742228926537700285,3169280052597579692217973642176,26936109663210230929838783651517377,29856974740725743986942745207378882,36348613611995264102518327780742083,24015403004542750683297541253534661,252563623901301424001009853841909650375,24014927634358739277657348667315144,24014927634359919941346655232824265,354245183993957794326849152608494523339,180789044280397931634582743388680098765,289791906767859638938543304787067802575,24014897915335315691232747059418065,40891873368057206742160748763059155,1611636444846032052761212015524481206031317,29856826167368552865981135898317782,8444846467283146585683291217150511344187792515156403258630837369006360339064754030385958130848727,346274602856122751956330644648507904984,359053624936848659371365339,2703702151933648721566110946269,24015403004542750683273349849846750,86579893270211082405613488867931519915473018559402049153569762,167502038204720104756529083238304879588,162184233775764140360870569237741704166,25962752021862366931282220647486440,9345965998061248061374536338015456198924974070981466049856437781365802813119244132050817062638570,337644682622688420911333418336500749291,2931567749135250637747737105388,2373973971095469731080074268308302556959725,204715715834672573900997489475398570990,52898340885445260141756426267232959755389790458178389198127831899985712111,28315135193648142646317009315632112,36997412994932974555168432090944497,40891873363218994166107038874833906,1845466296293086332446723813041624505959800985716256021891436528553225477554476020,23853213104340875800282311227020278,2901971892952276043554826052449351789286391,40891873363218994328232227413595128,38944762012252295673268945161786362,40891804034950016888066559675470843,116933333969600480352173641170382078465030152786940,36997413005813749779671864846849022,227315350190570389049341942515110712319]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2125224339914460860246848578566072537967821295520864359179038392076202575574766864915333822470955252049975805596670626756199444030351305576376297875707213516906143564949309390794472140700657311027882591924138728227879604885161877852780955786263160353692759150449046034110001415751974771809899390684103185287245735350849941478017165812324802054074593564953672924068490198990072617926677408649817370172546759579269471384224432569364855886714816501309573042244808526267077087622406584515475837647233813966112932260087031082648305297807736769322392595386018641158578096162756348037582762034181261851395872520077025259047181540240709506169063756501935290528430223449331606401014699161167159960031508233629310842397474362600848364040526080988340095726057205208218779197711974399521527703917062507361152698916438738943920817145223250814125372213370866503342989123438894469303167553843227137863160008817975231003905148352634561577401264835309905938488245669844294039941447485291720556306847566834748299287100445771541311163505306119583414196903654604443943672716265884070400333648718085146981543019978572699886059372782674250042406690874288450943518404610939961913969736982759340891035462331491167362041918735364716127930119300724054752201243326545736779007184580375507092002987348966920591208580787546978825822474143380900008985852101632909449265638356663830962037921359511755927366734476925076467208810638242764803001450552169729603517390654890846800723833750836631144887875885906112269264514984582891709794806594393580420563239182698591787370778709036721108310063304620211853794887608361755101901095197009085788363561754558092301893893854909621730072400070954615299923543281256122290012413750721013286646640098420084596354838030320420678493720822292586447891305510081083453102562270973330344070552482206166698489663684326473422610433299780355930019925784405367299617937314194499511964882356593267706652374532713641236595545517534448869066791720684585651619090320704180239429245446095842996150655651267084354749205084940975531881332257923312815894496099804732718685309284170316937792079904195021450909834667695630106311618723588680325070368945924378586320655733067771900635364327135472128184074101140428865663316250206751928172118560358864121869624400332057830720814924304239248254926569501587841158266756177354667706156393673391629409485083066744007448494271010228733436113329659492327794882815418388382651253311651458226798382519738790604454131981857453407229831934771756849785884106352930839894361004552119205174767094643462447235645087140373968265301580640174785322554225330487731636213283775600514206433077745303768497549183724359023707982898792488034494741302144367466494804762442622387142346682532962576176107254330540124191298405998096654616533161837636279007867795582505330010613447059882654745864728153545061582441892100792656926475652413343029017249130509906890531697052793403462201560478695388460767152679191509096653474327710253186240514346974947084559964399186697284150353872793939921930054860024671012061034430266936571400419882638454322745357936481328635690467063873267173998641036259853068503666134707025866335470213191027509940079465464321903905857695435176722938884115660999807123352752669983386578412024289503950458957584871674279509595180897820333718940683405)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5387822154583283352093532558337,2896650335486922270927977336381814061732866,29856945013239101721331419107988483,34888101777375073651259213396513799,2341300877396022094652780702639967132095496,212690516010915964745421159140854600713,354244615838900884223001227105633670154,40891804032532165068693313815286795,25962762000337853134059480454009868,42269383506330724808859309045879829,42269383506330724898931301593289750,7454914018342140514615582355031848841617253937242454251001435087213595,499380884426724465190286160720981395558683091139516781936448532962978620019742,3049098175319061122623029178705868187833375,22068687892318255800852101250421794,1617171361417440198823328571431991682110510,54455112777958980424752,27422946905149826026989546490663985,1426203646406363384273394832434,21905774902143333542426947486848051,23853123972658047252902510973785140,3169277632975053047279622984760,29856964820279730287409215054582841,29856964834787578064609705617560634,4437086614293694133112160031805,24016086405474351366305971874010174,2931508511770089520916028691520,29856826167368552865974538828551233,23853213104340875800282303710729282,9345965998061248061374536338015456198924974070981831068339506473144880473274282165939980564796483,9345965998061248061374536338015456198924974070981831068339506473144880473274282129906782814966852,9345965998061248061374536338015456198924974070977811002151102308187692657485446269279889682175046,5268813058533514346204580942919,5199430377267353556949168985160,5110298694438806177156432041033,5159845313771883211573554451531,5556111869978225804651614344268,5358043881839388128300522247245,5159816296010221388152397009998,5318272621038750063339484910671,4991680133381109799695511458898,2931508511032147689380639904851,15577564092362419610404890259657813,14274088619335996136739946431877354068587582552,8141604095638547941133592578218770630427721709496811459673,993845969037975008912787837884496346007271463129814106,122047519106602082881585457265569086092315010896987,41964343434077515671559410883274785456875522759202093493273469692433208412,43829788191502278693981,26773830569670458164952863059580000,42269591506855611425834572349281377,43567665721489318332967196431586402,29856964820279729801011659206333539,38944762012252738467190892680221796,76562153456117744118780201681022617181593387589480169880423943749466527380088262605722097761258673265,889058128429612224257709857596111422051805839384220795,180784175838518508550489500568850273405,1860309398155460978735161049672929108313447918509218845609591941663260888577184896,3169280043742926342063968490626,2373971973440353332822661843203198518170756,24989711405600417246976269611570311,29856964820279729837049257687159945,43242770778445114142980012639425677,29856974740725743986936148138628238,24990355211792098100055484337362064,37159692092101738279995128829875345,36997413005813306931700094663300245,4516285767311230720409042424984,1595471651057511637145781069908116348316134054427727001,24015403004543193477223899436586139,116933333969616434252208668891460359412122296521884,2341268975356205881830385299460412090520735,4516285765835365080527230211233,29856974723800044570458016686970018,265863855068840694855697824928510776483,627197161112516559821047412170937279951613031133021527713728619539674513271777100086563705151011095155879,204715715834702798374653448307358864552,423613657100226937494510459611664779779286332815131698370612632464864696714522136839730669689496204725534182382605481,627197161112516559821047412170937279951613031133046047636171047179483440877659508223845529201483817522347,25962742190879372856670636689331376,212690516010915964745403122748622673073,4991683760158784831759117423795,25962742118342052648240021454492853,116933333969617100732574493059120497116948065424566,40891843652658051479112226635945146,34753566459996380427636555832741417969961038425321494710162626,1030865047275685799563771276782407247379731050575269269679148047147190864307788760716254942407,38944762012252443301271327436412104,38944762012252443229207136328717513,40891873363220765215667701577127114,446097317110909466358944973,1643333277851200350167818181110087466559919368892454095,40288013329350044783824,9345965998061248061374536338015456198924974070981831425265769177299440572151957709962338308822226,456863697839311405540183801237510098460024945837976649035501091071929124951257,2297891170954439507351533884637,40891804018024022215649638399841502,26611551462829402259233055093003487,40891873363218994148061854039774432,9345965998061248061374536338015456198924974070981466049856437780797885435859651543014484606031073,2198832996892690588942999852260,9345965998061248061374536338015456198924974070980734942111508295956227709649744953670837884523751,45600675622578395649259,42269215117471162128203851665413357,36997254528935653899748888864330990,3654494503766829551582275802351,2341268975356205878203607750531360696505589,103857689066296004630471642159455290829407697806589199626081529,30912432514701915903784797619131643,4991680133381109779898933351676,2282720743974707281704133901520586946107469096820050953555284340832129863127471357,495762823700354852420928014392349010815915148199298479370400899241337643373822,244588255926579839505733129961919255808,289791500822561956476607513468725761281,10714332692948081082908847118530325522342331655616196730603761975422992840145810847276474833147145,232140616978426982589830413,343615741612568160409747186292697928974,3114405128404368115794575498863620751041787512733856765207,3179183572912907672899575452956,517868495836902060307058383730722469274446092082189599,555406625929409567760572181243700776637728,47371563053654512604450,13732465152881297704364014811889153839608921599601142273323,285800165773683075890510620397005116717,1742442458415276322546730273846432054678831,212690516020836410021160769756261553456,2248360270018290800717692245299,14767376979867085314798589668496693,14274088619338024991769347297057752874228421943,388068877769407265973048633,10714332692948081386793427507248654822822340570610086750628609840565759106321220901863045204120893,9345965998061248061374536338015456198924974070981831425265771171141434249525767065672927924032832,227315350279702071877889293716518901057,3470243078965059071955029685138757875951913638421558873052057680644239464705069445353668553239756232177789584793604822338,167497332061711025497335213353482360132,1906866607554789261012759123214576171238323678336592483894792984020260374657989280155412239685,3773497558581160744200061097288,2703769857682865580741826778442,42269452840646544884311788559406412,2416733410593332912086616511828,446099678294150901181551957,3169277632975053034082530235734,1486468365370321746775119793369729260950872,4516306319640423952865722373465,3248491284247627533779473306970,4991683760158262372412042155356,4991675295168948019971099366749,4575698425240308019120022459742,4549891071638355204385110300131858758770988384,150928844989036553697821790270452660225085336661092968837168419980312644583511394763196364824853648737,96623256046829771627750751945063786181236787270544504374203747,2060145019191591904061881324900,2009142084206554078047524597867788462298470,4415972265571236923769334239126186433024464231,112499002684698207139300233358566396788258353947600656610170216,132938378182530959275584872833445008746,26936109643868155703786464212030828,194748884720298308927348689736665649560902680286573,26043871814793216247707131812812143,26936109643867417779956117622101361,388070943804739122054141298,1165254444261573980250573286358040473245044,66690969631197032296141588486259545276733544048763995127125369,8032388858218151860399957738624380,273045574900775003630410825566879969946681664362270528985231784071949841705933777224897917,227315350190570389196951915093632980351,36541956938209240966662420811506031286971317458305,1069699889406013868998261839236,1677031144117637729024191920768487007294853,180781498580257865092398186884493481350,1486409877147907927196495103754901710280072,38944762046103104174287089580905865,15421779798341220603735088490120559051525361459524739257469813832633185879247339951498,36672904358092898354925688955770251,24015393153007870083274670648595855,1676335812055979835165234132060327931390847346025207185,2373971976685538869406929201194690994935186,3288099321908715335158465959316,180786691213871151520742576019911251349,353584058986549653701798473273676436887,106066052055261778236043557234572999429020523770869550491702680,21905626349338176376777806958400921,1860309398155474478456357731208168036439306400383675707113107219455071264157308319,40891873368057206742228918483981728,48102757998186975574175605448772815517588180831268786303875540339441464875066845950893480292710262256740914533839,5138003623870833910028381519118895573542753794380128876632521699147819786833688833004695112216315293757183487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2475665775198969145941942198744860235783144409140040764285493537656539442523500988227637528800610373182888100673936057558296831378266919858976241833652728347581408968094680878719305193101417341706038367077443979828211214714726790073545942111103427064593548327666221492582150728562103892535865134498608135998755258642202752382722045690175976378248393803041695314893503537007852428669829045015793935866061242970498278966987006633604265420363595785153801736227230104705286778172221035267655219051426543634195829648533433392853554826185283443182784495475239713855833064962051098657928490997798298416101285010048171026636028393672700737427549488916763776384646833035173560442229055970952287009088575254745941860927389423120764994871294393691354896545264146750908917623155629517498954031292864469268055416774578588458900126735244580563030994481896099562959768717996422130212108039071438518791054682933934961409497432707661535030326649826519873654002165428379698339736511903853286992390259237041067493214676999234751650151665630793000409367864988596531607889099914443725889790803511300741011621792506727210205924905437840076463077829851440346395262871669878940191368390319917894127951911006157611685621444513099056553270089631779571213157830232647281245296601759315488669034432268608190678521198583830250769823066906713599673264404221735562433014412627562895274409102896557660980328530474606624483221542960749052300940098090343574548160362082534162834631209896482819337625937900881680466721678440854540437032873199063311189253253697193331297198982555094558847710943545411762955468381646324519971513878321625386701325518400026416189590079850925277232578054798300676964679097047267965946292769612496923689462059498424138660651057044273966523056824752600723636083512204549537933940119922090868143316364076011740028582662561890717508733645605559595112803886709098842547196217119320493009156718323674826256986733816813671523753038331700200400561314055934227886817912890134945967533953697284496955222419076555043620362770408017993771012836101339599934457310232042720467354330147066596888103453810631969415933268048440813061424649643470108751023251404128735392654604832787723035969595758811850513218085179349039593358013542566946308470838354007500525743547841874987874743067228465406486508942917460818099124623311558831743497355056290943012908412177048406793101780678565895288407724886728983693677157731037834462152516658473093638633335965009511314593295494953287679172915035791251862205195764897120762547677695864399840601058567114272148547709447662826681577200228985391946365125116493756456578102658580154624349571563714600369831493446816560666494832181618673754100331215574676440524368561351955730524174948385019552031404245491395189941432223784122387080776879940675645612040425057185154059382210724309679304032631729226598541551262466167035545632575317055131639771871211305130224878572430894292228507592736979835775902073959221926637095949992769264511298257618447654140448367985740100055970593586649420212928864704819741332374512075108189094340642274067754100510229477891609775499345949333427495492926549612539014090960246029214122758616993557982871487089448697730282019590782038835955799274864115302512501114533628063649356102587340926380527722596797983632123517514493690122719591697683128726789528533520062138781690941427414091855957246898342139069604986487894972391897031763982249310711401293437831648042022907691860973118597653474117360593021771009988300124862641848495422974501367516222412389891519296582636206481826073375485947947648169303313655125549924275815582711632235121590121833827040887040319559559179373367149145525926607633267600002325962363616729533539137650182014046526310758122813911169787532816039943338429346814747938873828511265994987015253891893866873407099635273)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [124843250413605111073720323145231762753605200788130966786174615414032228458555022346655238,162922026804304582024678341265604980660350296234717513469105640970,185630155584802529821156445478791077754420914984462,1508709613137665802145415503259554294069479680612374032,121319087369427323371008308165183199401885728609811,12358972013249248286339006447249670580376738556513280628249,2177964680067388825655868675977414116382235,3307908780684068553995091121692,41216391921714895130745019278202397,26936109663212001835288658742220321,1607513326817116816081049305043037523398722384944010786,204715715834702797046487874998929102372,36348306535164199564146639960577573,150115300910421952044630672502452239674712531825543810448918268950405936344638985516986390387602265642,4575714142751846661379248821803,3248480404210452950499029423668,4991683760158820860556136322614,1017796326450663813898155357799849828476367701811500601,109370847480486844029297323948645634880569179465436651263077537941547806384519464620566728926581757502,29856974740725743986936147869996607,627197161112516559821047412170937279951613031133021527713729020953088086822993647729492612821518202803776,22068687848796336359231651895088705,180786691213871154472293705198686737986,16514545893316852563794161369466434398959683513886397385213170079065162367277226628676,921570136329438242433468261916099306944085352131808833627187746528,167861352789485153961461816754755784391656227598165981098718369523,2896559281503001531221625884028547244300020,289791501060241607873256039778228803318,2501329076498599628596931805627034159872884127418636408568,29856826167368552865981135899105017,265862394982954168886102676221156923130,121319354978374359577964099074269142554329829447420,26287161677905389636427190722729728,8478225339786434884097832656117980324372031204745655452731589342300630848154754515892637882488579,33207904660844987029253,26936258217225494326579274665301767,343615579333458902830439810956124034824,252563705030939839641123597313348867863,42269215107799165185404467014702881,40891873368057206435948964282636068,3268310416200443119517873313708,5376634038402240152865824116755908755602563038387364852356227034346826070839588733594338547932886863645296240110015190962,5516518345920857878089835911094,43242859928264339102089824987944887,204715715834672573900997509266607871928,10348721929557946407712505632402277769360349117,353595011656118440685056017081438377918,568963797815901824351996111685568965852442769527094842983139433678728938928264632384664851054402417563584,40891873368057206489989955955890113,4660951431707867745091552146928180968263211167965960953717878240696147469029653033536212974014180139554936770,4660951431707867745091552146928180968263211167965960953702904424734198847370635963473756302758797299522049987,4660951431707867745091552146928180968263211167965960953717878240696147469029653033536213269324234699386755012,568963797815901824351996111685568965852442769527094842983139433678728938928264632384664688905021938571205,69453588600573953167968275352242305401909517764537944699867135666198304395527106901254474915653982150,568963797815901824351996111685568965852442769527094842981311575377498503450151737110214215837129088538567,568963797815901824351996111685568965852442769527094842981311575333940366642277936413388058265055842637768,568963797815901824351996111685568965852442769527094842982774058269396213928890365264406198920074401781705,4660951431707867745091552146928180968263211167965960953702904424734236958995731108579245020747895306247575498,4660951431707867745091552146928180968263211167965960953717878240696142024511782298520797560020461231263553483,4660951431707867745091552146928180968263211167965960953702904424689586467272894701000757552357418116147419084,568963797815901824351996111685568965852442769527094842983139433678728274314266739925104887494208070457293,312791155741088584235335640577111314366564154474308830271358803746488253206249477594709671461389428069878515380623310,4660951431707867745091552146928180968263211167965960953702904424600394376179452224624540664921305026379487183,568963797815901824351996111685568965852442769527094842981311575279495187934927782257624645465700611233744,4660951431707867745091552146928180968263211167965960953702904424734198847370635963473754974557195194610063313,4660951431707867745091552146928180968263211167965960953702904424689597356973574717188265686372669213785561042,568963797815901824351996111685568965852442769527094842983139433678726945086270955009231983687150474467283,4660951431707867745091552146928180968263211167965960953717878240696240031150367511937938798670535003398576084,4660951431707867745091552146928180968263211167965960953717878240696147467700343868481874652346293412197144533,4660951431707867745091552146928180968263211167965960953717878240696147469029653033536211645812578034642950102,5871925420732398971548053488085028137405058815040326771611210568264201297706975354323751965368451269736372183,3228125138764376825654134300644341954226498806096071243609285594021569742704107175810780042455370703432345481663744153560,23139521292806531960999091650714594089881454797303296212900290805723626672502675019231687593416249737245098727609792005773273,4660951431707867745091552146928180968263211167965960953714885085342893779853171886998810026389924789706921946,48102813046639812374921654174392550501622241812810356913039036975220337030815542102620182145222724882995469195227,48102813046639812374921654174392550501622241812810356913039036975220337074384312815629525545818635146955031943132,4660951431707867745091552146928180968263211167965960953717878240696131135476040828489965403831421310574106589,225985959915699186073219292574438266846,69453588600573953168116514557973415102102253333460915171489674718327265839689167618403397544332859359,10055266896298289408726190801116037431737120181576831054605623822103063298916689259997183092551827902987081697,44045416305798143902853413267250978224454752896048689772777317186009036267169262821021593116079870537803078037589851849725922,69453588600573953168324035692903417721087934458156173031345457018970218538053633007242579356359432163,8190464369471781347296178847363817389007307834333369309159,13738413399725663115915146603464699642613602280,14808816497495610552173645066480677532130088937,244588093548454721301092959734627473386,212686865177187307444816906229660817387,1034939616673148789562723712905026895064945215423008988193374520665747306100232643699009492972,29856964834787578064609714208511981,20991059131031533011401683497842244708686999989891382784747122318472511536236430481874333681869738512008755789309225151338485,38182514128552493072795035028889274082311091426854486205686902497013843302388912951759665020860682316330746091519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 779998982031229052327179428498820218817016967702398991365412721590701638747108952487935364132825964373417118853487270220348924029061080374515795469538448422868841604272451308715932535292416660956517844301841545932654022550760808098422129272064227455676816206210463778245614478429280020480821164035272154343452037694538508491377338510733981431941000757434507895124673334400368875614523625156436219305860149507618632566374270758686361835203266565938086315326677836041731891506123549087026135424638203581687188799816683655422187095135953069461067026285031801905673421955246877417320726106241598940058284753226970754990603753593827031714456417083101549615853454989809233418525339867110168588285504271230197386615699437870031631544049325255544678436037316026544483642527443741099658167736815076152382422524684786944533290560689000267458860578779616584306070173234257588885529744246896057976030545538278467975242347515535353890710867370232975105217627929763885862220584014427568403824804685056178163970166101149649166276308014041698961355396897618650950917421814263020068359956376335192894284579677953334978057539066800145109255064990289838442556438903906761800247326331063961141824098681102894861100230009282850838143069032847837143592123841558729156558511374531575340751466086969156247382563838000737183260030075005266297700939076248413147750019044329542709998792869109984551811128461558732163064884849144779942110664663126886362246246500334044785867432915834355110472433695336488219558080545687137686482555018451212543998896876515204057250739976652853170924738147644480256024229977411917671033160037229648821337604630303608097928780888381435371423155115803430968862699314943994685405993523842328843144951538547794926757034769054386982759361455427875218625266639378658444209369045300365377957711722850269626836382650043311517665562753667522358194151510793609127516501806647445175092864491845527776927634345587240897962101398104571520037413824849722664385656394382053286911848489936000440019857727759027397616262266026414412498992948242826760384952762492845760797158114251070485558412819837446662932431672123879561119144584722382671715473499420189840269964205938207014395210896813507613411258290724962010118438245200681537500401403535849334201354943766295226336035837746613317874189613426932790118210369112312302039914578543067647934883479085601091800770861380673004412789704924991091331031631647110335829590065168564991021326610874902360582942937484141050801412541776399236378735178115395117749436645203223182175733653403462292963031287901719423394473736410781689701167909289217727792703826822350087889876935516027391983328741823298779663716507032267113922118726961381099119825743457236345111098901829646697797065232177176896893160180007704545080517610308592318726812393659835150986997275779276555190812532441702710182838763417979473872014359631207350954370023439297899342664412327632400977017970363839054412300567600928987428708117529519388359058630357403398814500182219796964145506612857735327835417203185673834772149372378338083976191218837001731876263801716653226389025809070785582650388215471865685292851491873599488487855003754760941577502729766876796517068804574560408093185934185576533324)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40891843652659822492663888360478726,1595382863628683746732840535666752228087485845148375089,264596119242419850342838708078596037902292012449537357477057122693724136098698837843646730,38944762046103104120243892710250821,289791906470760074139114065559625013587,29856974740725743986933939718887765,1508662845085271205277395415059568945777680986986387801,8478221264718500142574252362334265798742905343853198332427674524712194331089251200101291523152219,38182514128550852567789995187635658503772801716844622210954546537158861669746964005719385762095649412882276391297,4660953672000156857809118940480965095776091503704638291658566637255551441556152159827574927904635782971890084,38182514128550852567789995187635658503772801716847915228864355888871744760475812664331453013548718620075133868458,158194359307965938592297879484937705936,568964071289081647681777214414180309542979919885820103962227372711857975817648017518137201441305790618066,4974557773488521622948221176815594360793978879186422245395794120251863,164065735612576550598403197343521080181718491109853,9345965998061248061374536338015456198924974070981831068339506473144880473274282129906782546532831,656357158089305564959227395832621580254638289963105931998858007203090613758326029501539957714273085864914668906191331,5084117238639342385668598464744172008559318740411267518048407384394421470162909663790296757697943727689480610041993206245,77467615738346182002224971952798077289060570536422,69453588600582905108025831443392725151000524689163884839643710517221104542129076763980346565349972455,4991683760158766782167377418729,122767925149711262937696751333489776410681493671784795620403798265187831352721079547201594140829784560,1580507336640417730068196340067532969695440637473921521,23775039039284600272169430545164982309942827513,8478221264718500142574252362334265798742905343853198332427674525037019895086937068838981285812730,609280023460963319224792268589969085954510877128401518893536282971857833447474205841894162799081660979707,609280023460963319224792268589969085954510877128401518893536282971857831256964060290167939846969101490684,7339764534966044779720696191166788697597833950970577357177970540895439722699987381945951513430587484649134589,4991221952192211511089498264289026752139353105435865242775849230105459371603250167295031854329386377957972478,5159836853800137316764074809855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2225522203787564536127345520005104359968570644601773424713345197714499952994616542650436210682219090648053692009152175741908770313979311578312269340245753821631924135839151695852341309835435223265893426837954619264065044150497141402012094420392294130309555157735541725556083635647849820118584982117355797681959018908359717787093419367834390959043800105453235056191833198882614850448339925288246103438085110220803389565436553905175293210328873621992589493934986898226470731568794894683201728828101802987288446634991931178607533919168166153951487377211413543241799022712383158836095374250283189752452219459936669887795109033854002625306082649189733866810286049595988316815237804400195070801285430400142848270420753313805796411337571752900835977997154422313190393376233250331689048507153836452935483028333585360527447541395560287500248091374866552109550900661622510517083866193734237948568109506467414062745741110161789054475202247312737067782449155210355148256014356324897225086005056216621963986926522202247362452980089174395148192231434695910677761221535729533256967781542453963666364043918844150965535553908363808132945594116972834664107133242514061238181949224804842863515305042858875648025749334120306158969859089329728310461450918761003640113089185850392116470823460685407893453649907315556590153070782784324583388881156919757063592989673179900052172517617320706786084906218638469915003280386108761680548270197636607615779067239155876233366050143284724648109619196953163227739784029935123013921758856482981657428641033178189067534797065722252822657466572809991818120178835896163436867854252756581792274737490027504856775364434912034013261032251395136994961361442784632861978176754805701800630543121136996094007788696187049156011913256250173961701040875090228776465862158029484310134605059056181010665564068103162025984814982124507435866552163271685023852933791697864759669991276570811977241734196969865925958145424887290581474012665628055861568558928899958656692623974576226755427581956417637932613800512860598194776421986648007535068324310845735970140044970608793368568962151253912321132188113942165999063046427479287273352332696084004012255235836989860141281527399643626509099823578247276520230344664802541073431948696137702517057648370337770441293318546166117945354861932972247050875250273695842935516024368679833724307028830402637538427763597965843075355487106877738310141515240580466262491843832047987884604428692483090249691608294286713457801221037550115852579004954900552466852346977170012476613795870146239409916766228339064441643717531049946149778517464343725258283269077542463547341107529375977431894491177917111197599744272136181430553097021310800853456961793885055413111968717313646438902334072979475609142202234964996680624484839218423972042342369195342216509864783041607401986566597639440935341523989514016875093212206509578141473705974)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29856964834787578064662482176481792,334955235183481624156939630846408353001681556600673141299771448467653074930989380396610683227751771388062037826443777,492563259969059541006055933846962093000131425681218203071912944771312153590564885876103192997108062958846822167190018,492563259969059541006055933862379234834574328315962446892079378656794171357434396000242225989105647650287517419280899,492563259969059541006055929785323342747143435926138776584442131513254647120777808423318543418984091141538904799287814,609280023460963319224792268589969085954510877128401518893536282971857832798437098525040619156379025906183,4660951431707867745091552146928180969698828334576161526960980943465789155331520001589985413744905857058052618,25962742176372263093368073793346059,394058244478073342975358190996623773709289405041024321729649120363961150232434957984552091466103809890773848123611660,76562153456117744118780201681022617181593387589480166957242312128062510598509966763854063317716933133,4460688102808745235149596245723932246663076366,226114196687089681102500313168478901781001709888064828371006381513230287219954730035552964199109265955598243255315014207001434640,5376637732641374988141285799224972927789886828130943575778481101807743684957140763353385975371281716924154784059083561489,204621024028503457288061393078810741833001484196370,184168653947468969988454040925238543268977158265363,18172376793522612617061675627763986403433425786106775221092195206560810891063639032018429251855816199683427364016218894379861287955962390,11539956796951374467675472095049641935207499086551185696143512976089346148269272248300480835541842623668163462391049254600033002628160025,69453588600573953168235096512860792884609310981889655787801332961416937352151869234877290982263593498,9078979841783096182715779793481521020730462499730739488236954323904448814097743340606716416989723,154207973622649109478481197839203605020,2236789349283606815330497121856824678172998464082778399263095397463513422630147441715060185629,112496354532402129203304231190930091179697918961329848215575070,80118090486559870136765004944144319826402709460070205514970824634236485821598600351726088275981019747343455590943,36997412994932236667391085199465153,14986318988001863129339511699606688587678567194373357305121741270537775243209827361763970938674148,552916520696427225416874988584932091886084291420539100609840325281274989459423749322200298333293332873395574394690546,67494490635467072143636213924617432264885811037720274097616829701515137945774691598911956720251246322660294106106,9990613706685906784838890626815960473519231160706249806136860271499171387524309204747325515159392935832264079836268300946346835673497047807798909951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 930065385778046242615147012449417925096564660655151468878550633718423638297069812986149796558296460377307012051875766692895947570116021811229899248584058142297265551901236916180718131389769540818144715993315914882369376372595646127884910578087433200993816125097500631478630672973690634116487269576882110295824855133636883688244453872952276954460815549133227766810334088897249113089648277154758834329242194479810966937490248912188461065708719858656405970500592098791858570123349223765273751630835414772909509146141083031602409302848615375004801898399852985744683621743790821942307993919790965496724638212125166501384691394067042234560954873964027066766370380273348912819905314752744212552459727719853313107867310940864724009500011811435406353374254129796923310619506581237261253145618293006985502353233684784754291273800657695003838086360710043600969963686416074832745100024697005155931649634608154026207281508393160354544393753528768885733862734627388286353228818601070692502419153357278949848130232128361602895130451464662172023095428490503069677608681314425593965230087141974677803790159396390379028336516829878713969476810290336183619777763072134269077264702938216389257254745248540892083617428113760243319553724916521530663822171263649593671357213550347134688591207280478715404621293002752949803662178195372074200699392230790845627479377996263600731310351312767614452911195614515463417372622758537656140655251973634701725420527082489804724156551244144876317597281373239348143871062610330161008523509147729879736349814772527603115327339822828767106284917080350216859060322769878470330150293455287552230397611479370824450931363039841188118594467937184165808840550094629006225120553763930837853694959916314563475080732406820636364634187888660244732634741053491375862681892395684386736007259166190602001030432742978998113332062628934626757613598548694196935909688516895989624242844536256389000510742386957698233301431030684205229782685073666585923756550931612344850224153980200961466734104761217192786131536983558343641373024436497083046408342413219745130028953635129599742757057463169822536866047775949574690430146000115332230778141567259488164008415957991193903903846185271810132776879883201814796151476960371186823721340857574962817031573257999722293948278308235493425054644082662590583177023380689841268647845929586323503242221413363129822389784898108851239197330507523995758378105542861630615608279754324703839451176209260653776635528371453750444578225386195425432906049876334272569589134829379354995910512180286663309303361014669167939579648505154565851898006454564724649124335889269336400171366307530771793655057952030174081099917659963835297533565644704186978118611686124474217119853626370788833915636040715167239883472400871202967184470847397862428893583914437255050819676797134258174629538167727507917580706091410971265401763879008588997071122264483745942723448894143544390502508850833169416996780266544019308256628073814)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [12176669713595661789124588678588963030346865790,122767925149711262755549261749338833396242765841811789442857849271191717559619340156360428902286466552,122767925149711262755549261749338833396242765841811789442813247780794656313336268719815132179274505727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9947840358562769677778991291180365709794240098199859838529432969722905675085287618706342870056992506110366266912732447594775603537927861863106418397872741112437164186303416108236102019897126729763875146611289017447169699544403948971106267417179019785282173855770231912392059139665583947872778874559708842059456396305764195588294752546157911739004242435104666442051244415741242840414008962125040776318680699608154023840718293569106544775372833580459969583932867644136488680890583129559923766227083901202338184188393709191910953331427283595677191773191397002513712964552949242722182002993951043078713587374805945771570113222535739166558942891262301522083814134627160336810587637047693865571809170364114528046825327375162670110344936982741840079354506085802676854090178064661763593142658026481259642419516570041238700116156585240550561970630423119893159618505837725422940957902241693087725731994483490994951910284651802405102490995515759776093967273471251084654901532082861845646732198311135994859273829869723041044128891657201137339938321832319816419798290811887110965450812738148142363667919871920841160393900747824722459264079143329741512922305329185845141674472040242389882509895847172898745727312129742785826766828653518685967596963074598182426982822039288085416948057415827622413656823521987047381325674701171273956504998016661055287957833293913883487719745140727245242797093153978957257658583840425895315267650006825035040655052315470716329630962211374182009375439261090098366814727938396645510155598284494899326108544311487904641398021713035722553438571738064976796663330162536160020342417396533791325602132152980827349860467901485842528271595685401213185996013523656262046261342755808886652912257849848238262993959991846231462048652640772202959888514167141950147855572487275052269476797632402818993511437001498287087706999603521348648214942816577228023534021488779517616195215585856008314102462719179467466425582197877305825654020083464742528163293121177979949332180080584156683010765722445043038457889359944172492299336987313436314531436348431988286529559339964882911353849845039970078810037038675147277115033124054935125725383189314405084974490791038523418354273951413139694946602620419425324569953103146532984868732873982237933130259229574127149739388591601077967505544111090800365687696370235083831064167592114983334836253596889088501824351708531494641514913756548258210309718060679192663981658524831434084685160995865388314205955605914838665675132534380815558126080419925780610238282670835185364304390571464470458301413753733516642438942726971250760633434782911990092804902093728964016366623191386453188740911432120901481555033259385695287585836168021073756000250110055079056616729606052393318269992411597025859794089515346298427211425436712545712999928)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [100895417901881143511824239478162619742713682905293276828471096895183794282402303709974738366005091844,1829384642090071182780701842149180671516698089865025720636904176841909799326927984177285537285,38182514128550852567789995187635658492012225887977152132734193050710935641654781378735302505811830394691573095942,69453588600582905108025860391415034480049380581910137011620673834717270952270086628376348543632383495,48253119771937337701506580932587068071374285495940489384764303597398398359423545515551768434462374705736884264460,2379059769841003442827098072982555781416620733906284454323837238592633612665986605,568963797815901824351996111685568965852442769527094842983139433678726945086270955009231983687148058549807,87771913553183072329854511837064937664074292070252303280378438983495735511563629953536749188644183602,180784175838539060289296848475253907070,5890273409660319564012297622198519168414192719983550469441824102018864521041256628389512251129372068519452418,5890273409660319564012297622198519168414192719983550469441824102018864521041256559063660534780430312993300343,19489257634537500203639587413873096961364957052165601676832713532933361339009673043833,5890273409660319564012297622198519168414192719983550469441824102018864521042554940288633500829517473233608651,87772781297916414713811875698093844916034827205958544252251404897116538397667213426330335009824677851,26043871814793215797347174445391837,3000245921523029870691519335963039359179955510582556189652278836497858503041204777841739605427178663336652291989970243838299024236537,36997412994932236667391087615385594,14317748164941104981568706742950349455287754751]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7055716320342960968150516316665455553168091655416640501435191085131277224849722473816825331674925130635591617863876105978199505953565823618795548069659801491063500697823859285830154915174588072216770318926325299102255166942087985056982655926544622226742552916812721545765065414905548664492663715003523933324999125135890660096709567533515110910474911743135040459171521709064072389568314306920618442811495355507736857524879807105507631336423611283979165640388111736614483979034722241156826050547656692621347554985778843454720355004576184408910748262580471751253311352823823789057570880143326860411849803144099714167578458346518360600780501811731872789095773555366077594167555835485654854204198865710100401055837888812906384764411593218969160009368672657627951824501663895881473546380418045403026046161441704569770501421804977915882535081084831829791505590133808391573553872592986128740914987471203431264995103666014712462625837876469282318746719798130184616204188582222195768583641475626721155475492241926098895134585233093799045612413160585466298720088590957597826762401115559305027756989216402659322900121700622241641383420731471003884565179017535428765699222088570715921494177292826940096930150277006385505283682288280816513978622218957583208319047680102213159862045648002458098416510826723409749030354292483509314151675923343802756755285552580124019218737738265198773145868727942760090683244239382909346129143016830923298901469112160839302585213973755396063170610385720652663550962838751323871449022149037807004677648002232760860178404061181790805404971671447793331777021419152590674408126096775131333353962493627882799644633645764302862189116651214313772056049498553080719207767217581394164645121780127922401904883433261608761057415294730437730335584693111010598583265599974043716938834768092518114661105125579860289270773871479830733269022657223449246811728137951190614785590970777284506258769261580570854733818852773519554738495433799321344813964360186528495883060279595765903894969424914509403695042223328895240658022356087453963609723094408550845713753657504627558735402529387549556015188211970222036001416241145086564694694456348983143134486148706703463857764043303556141454815694329484785056759354468121196970939372350402610564980799472158965135217839088071191076342843433981879670678165302901346473840227555756601845421953499263494978264206077478436209066708691968964604874113690436496316528353240671388804924265957543767515098164010371925894233401169164614558576194626068943294006490423383344880397784874022560953493291308453287868841583346705702705126484930309755247634693544832567326299327481746771998603798687488655802899778171092809572465591213664657070448104670536701289788956009988650791087739587404409355770283171936122587764509838825665996950748941806676579442306155362530754159387440054564832)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3564768952502452015338016190632094712113240581051198038502638106283194608734478378,492563259969059541006055929785323342747143435926138784811362316352687736542295485425443132356717593186769674229096544,4697654129345482357603314404021476049252563268710963255361232235141479780792074790816487831210896357345829019,4697654129345482357603314404058531327059898784312059463860653126403086383228590171942927374618178682473259165,34887557075295159682549690362437791,4660951431707867745091552146928180968263211167965960953702904425135677601805019417572272174267585509554495649,291109219538546923351452626263831140292548738349912669675234027683037280318526302427025536372092688382899962970820037726104035490,69453588600573953168086864546123084823811605188112128024084996772878820252759814010798371288574435491,2562385147831052732756653634395607681888571435145127903454716697019839294688062287204995691325669800999316629516758130923,38182514128550852567789995187635658492012336369855050166186306530116956954870362224676275574800268276818325381357,4660951431707867745091552146928180968263224654523321553489539371352167597029748975392519599181552747230109934,8578357880239132882154444372377431717256677185104698215067859462229094815325921095021788963905775,69453588600582906079375138747210312411187872039530546949520673162885295974176220767730004768686448880,69453588600573953168324041120657600720284594938046095313591137641000749739955072356816829727287386353,625545331550389955686970664329497124266649020436535645285503462969757564642437937108416207472668633903909775677169906,69453588600573953168086857307792318273072268666458502521503393017372818453279002244963203935813869811,69453588600582905229457498398453843883923287804241025293467681077574255426508291506959379991407730932,69453588600577931875661739004725354327715716960652802560381417662077231104261584518584471602522595573,75759250501384472633430338871557691871229196115129314217553482130924567935806744391090138142955860056498354888950,82372746414475587370289888028412253561271524761537862011232462889704229021435775067026885798747754842262461325560,9486479239532751673846707219081117156100445237969537822621648751279543504711753738533729362443986494638104826,4660951431707867745091552146928180968263224654523321553489539371352167595035907001523395934669481129661276411,689573290951031941168946830540012291720226822656563678254234372125546793471581077962618726816033006566026094378590461,1191613656427192413969727261537764598266117314046598090511494202778115857893941879675267808616377758097664,38182514128550852567789995187635658492012225887977152132807821691669680502241230683242786429504667142461075857665,76360514105272211387537064121382383567106381944549445691741770421284368704462976033169123347672650212286604091650,8478221264718500142586918447310780619527667535073132736700046725318339325074355775232850379514115,568963797815901824351996111685568965852442769527094842981311575333946348736176345793523270717621502320900,1408686132440353328573666027227739494043884165838767785173768673839031512239460032795171653142861010530914301715309753749835297693957,620620080775840645785502497244208023211648602349064001001607283525922886309981085451660655501500178786333759048360198,69453588600573953167968275352242305401909517813607735388386695884685005507567552556322915729862140167,38182514128550852567789995187635658492012336369855050166186306530116956905861725857817242154277721422290437120264,568963797815901824351996111685568965852442769527094842981311575333942361214448267875117922688018671575305,25077355767040583982591027919757776502488445755570469806300159905338970087108019468296910924937724258910701597079758196352535420316262666,4660951431707867745091552146928180968263211167965960953702904425135639484862850020139514225515782918809690379,568963797815901824351996111685568965852442769929074568301663812687339565199123028956004097446607371477260,568963797815901824351996111685568965852442769527094842981311575333941695870273721328375518371973911650573,4660951431707867745091552146928180968263211171258978863527229953534685718111378122392772125463164975845581070,4660951431707867745091552146928180968263224654523321553489539371352167592376639683852810631384119732624007439,69453588600573953167968275352242305401909517764537944699867135660881392412387443409729323065126527248,568963797815901824351996111685568965852444415835366400572453536542012645553789023907813797776379923767569,2562385147830997682055869567607695887290893555263893678746202184721420300514263389334471513609089247245726376373168218386,38182514128550852567789995187635658492012225887977152132807818690475042408952955743360985776894855024421449605395,76360514105272211387537064121382331692250403626893895931940486529101650439509845826196433670675014667204525400340,2562385147830997682055869567607695887290893553453537937582970516846795416284188239982690997948442291189356123567773819157,38182514128550852567789995187635658492012336369855050166186321503932517462851870409428917254653482707568220545302,9780047062379480827332892293679784284522405556583077806460060122721069632851079793966692770403874695763042583,76360514105272211387569656697003735337249450642348636230304209440352436578829301803269148743632999398315806269720,4660951431707867745091552146928180968263211167965960953717878240696196468361180483626658302661844901440889113,620620080775840645784935125687792442230450856197344463945218778336629000015977041565066995898081572815858710494683418,75759250501384473033948279461684651610272562685118710840831875743343593099512916110864215309349582767754987020571,568963797815901824351996111685568966027689005685566592646604119075411719623395797103445917875582313537820,2562385147830997682055869567607695887290893553453537937591201454891664002234392813830437546698200389612416003610209526045,591068576128544786375659087866684358732058804758815019117907628715905683046471537287633850540130922702815000919122207,72151925796941502243122447249533220985845795889192007041487214228890023340935581396784351479514836915524433191200,2562385147830997682055869567607695887290893553453648432939199593560798042906340536246926844107733609010442887214208754090,285799435537612702230394084892914164139,4660951431707867745091552146928180968263211167965960953717878240696240037131893492970059341293966630032875948,1633829188361960518498931056061880368055757124073095840575834693703889194549647660383679390164,249134479982866029984251346279457179779479877852641976724535874825081995977280261574917244665336611842152413071070156279177650645,74648409204485000419354212752751163358473038362161115841357058792540742585239281594436085417290867159,330042799737249488999391718,611519768203141123435349710870537530232611130262823860972396891742340180558451158350938567503451288347126,330040438427905065587155447,2107478097135747780354699465014265975974092224710712100273853639382580011763013968951395954802647048685760637860876369678144553198079]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9380559303647928659153525787436813933470078122434365570849289573417848621721284088489869121950943389481260721345461188808436085958448495308304089094903361909262337775388819450233977247866924011310681301223012525813893818527489328523098493095050070057677764788184536506815917790805992637829543414435327752253174002762692874259535521727960566776815686605153419614966046383781336455418105988339050626916845059142274269529328703701651329400187050017578039096141852194866604444831328035823706854897896019923314809191781329880459539256140909450102447685117387552841206581202211143870743999417944621931301772810718959372132768217255106300908150793378801872949993596294052078398046527411284386581916382582200623716834849772940537751616769597064934595960735339775571004035810026479807831272084012482980169305213875388245675427494105341059253137251144388126361301119642532948951333284059704343194177881562352093632586649773597121431201298695259979534694941486341968427824114981654762294708084891129029701214783743180424697747629665217622583539340962819820829914756401774379101065045569923870319739847900023895554071127470357816159016325391583891381843368535737428990040581674932589537217709334704202120674058857710847660467743308049630255947562104114805698281027669129731971520515647261515071176512879813317052682075867130443893916258419469754119087287365507990775919372786350251336697042058103323498336502245216514418828106728657394733615727920497055896205015103861028836695737112250942104287495710021849892089640761621487392875422689188605125916617252554571798156675411853992065889326228590818788402117963122614420942693210773384176389454146516663992965902271106934804952829594418857038538122396362126655451236540748089252153209565542448150797118386959429666677232703827377229899915993225391374210984759323362627977368510931757943510531385808836781170836354557107585302647605874740532639452810911583542115023123540224624050274728629850553698718393941050941243091804399494168245080087416110955265653318752101217374346730484866109484373410907713518931602257351947458100007958719761740332229134114848877932624023725268222151915334988041854168625925210079389519248258675675034254684107122936811465058387869412146179942169342679438753814080426109352754808851188323414797129391435831415646176088421539228217577370116425374719226687656514639036857741359157544504780200676422551546668477350663853395722917334745915429087342071229538680239213448013823673497955628166660022238801962108549903878107596393088360666839067879984196323656011414722190675014686013603172431901424231608753367556240898983197192345000029130153706568466837326922775305004718740491133185233360270642457635955378434296894260233504860844699851756112207172854629906679372846638590988911423412836483293728106231342287501199717707879329478081081027911924357472840334711791418847688869633459654262649255513618692789790686240781707969359766360793844855665739770954372959036287379536780932175720434931618736580580641956637999886095908224468562238535340435674030517599568175935206231294284297459644945947013617582746536644415699520005482751394307932020)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [568963797815901824351996111685568965852442769929074568301663812687339564387816736452591463338303746581213,30411136949499266549470160039075075527993906317324702943355160357871134079646625591306070044744237659422540135133158710551267,3061322500992488705557937535951863142805060174173241175481188921862286126593281496110083105122616156905186188192292403330793171165946,38182514128550852567932595166920436634684800400119722559277218240631446849753233424864811046617448763972288357117,69453588600573953167968275352242305423301880576845400739247509706444486470428698295484629204525490942,69453588600573953167968275352242305423301880576845400739247509706442295960283146569261677091966001920,568963797815942566069326200110487048825985632077761217686254857286519216835996121892143478185287674340097,38182514128550852567928533528170183646695045320693235088463960183124977062675780640215232922645631456054920454914,1034939119228332536937542260924533668968279714965215962027490660014979530021003009127547511556,4660951431707867745091552146928180968263211167965960953702904425135601371243507054879448948371462940549817093,35534320707623693191347513246518926704944864641479254389787580793201343070826800825067690816403091126778959006846435167675143,8478221264718500142604106335556944742285853853159994026570551219741753078471179885298999055459081,38182514128550852567932594669597200224898158217770944722642084168579931823443847728881855017171010034354786247434,568963797815901824351996111685568965852442769527094842981311575333940366642277936412502614564913631306507,4660951431707867745091552146928180969698828334575759547235660591362289215356506214519585761113828335336661777,312791155741095304291583695604932578355538505266739246027187096804179601357695414519009605041107570721510976460530450,107075194238939802585717095318563369425196729007870963790193431,568963797815901824352117617425085693928146226911229512170583432287556594075593997758002523430320640992024,72151925796941502243122447249351117977617542736490819917777080584287947267272722203777882516053932083448012448538,568963797815901824351996111685568965852442769527094842981311575333935714263123419785088982955500847080220,75759287204082110081238100294868638946937473220152394869950352766693836342938294174418260407778861273106067071828,10036473376512141937144082348579855832362427223,8478221264718500142598678581373945545625373963237711780889929189129372021015652214141843157394268,28337477643101929251677,15239654589691634751801866081295286533301455095629625852873609490879057450114320802654,36997413005813306931700097079223135,568963797815901824354181703123075531065998152776724342929514769189620853257365711449960557850095352128419,1310985039853303936100901468075616868772564336923772203831507045373214192315125386270918473783700764055611299424696734916089204917852008628724659,8478221264718500142580586067430614890090440996830104295287855754025167612478201305796622871012322,362044114443502828615381470915257087492662116773289268413907679844554991600208114825228842114324115930542797974774758,15577732467927930598208705726161901,591068576128544786375659087866684358783934565362829841200444176648118246139016594089596023546714478600735144819139567,11182374607736154216639841230944723188028430322590350255092,2618983257210600551123058102523333690696695,15118222964352999986575048420925032290868965589112767598334339627993321037311511929848,101444070179606742454376638222087273988803396251892882880111609,4660951431707867745108463565450461870934453774497279730484416795418721070945483871800763956600954350163043322,2297891169773721772634578985979,46299132343069508455902536558049539834567324366136942467470610285693889739561938499364422887085236935565250765820,5651749553597352106433415107183781718086831587663200984798658482140367399849599572853636839844098430422066173,4660951431707867745091552146928180968263211167965960953702904425135601371243507163831471917810385343851111422,26936159182021465998391956910679039]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10203205371241182267579218043671063795003427954163557036955840138370748900662911874167762270770039744954391033889536885843853726208264473025290665579124236142969580639311888664863427446527991335927240653774103829170862010591705653025104230418852871276398794715022455855188473928597497498534123114977976009838472308952687774081391386702896564598794433727939018751091217110384672582747469990160088541302682466678207996338490934077752680074525979967454475395236737867964644489342179937533130482625505298180127610179871419601267888609133625146723934399851056270019927847891503181470757778563696229128113880635978183028240378417667422535849899345438490045295346059866433192713428364812855335320714750407216267799545984579497617715864622368592742777847161675555105391800652095832916347137650497496298230906036378606232747918306833812250104279359156832296590521352583548472429583155542347869637637692506180990852738759993180161978643143011671870012221729307511594362343291557223046142845208918753238841578570738548381766322414040012080528183790411154098520203884655259407199972715059794930694594916142628231746348698021746825074100603692775598367510844961209911230304656359835592316031189496863251824814940800180551980917074666565195329813058880552966003697681212270837713347683784867449946419999317441031315327758600300000902374622045502715359246726480257904002050593424267124976921907759675092229132388178216630003031044058674344084556944195690968053517306263236262025284798584468971107409347656771246772193434603287339851463518167591175716957525275792515989062862527561603294292490393050390799289636435019755866525231399630363723799692457659353935357447519556657360388384224276824799596761897412364980660453805754196487534003657848052521961653731661414432739550910244789161678090969273591074414644939919432072447123680628358328157076545161820612591945845206202645824086437052278736992996453230979571529347011868284574286611786264455283660307530024676566751825975946318096198752856211941567238232285276861525325574388511578021583418565339842841434246806474337617578379302739759987505827684411454707907174727127591894829699329388759541153012923168358814108525417168355793064409165711713898797196059698070918793387248236387685247890764299786415573324459638153367851614146738635606488525717380801203205833427981340441868972219870289929872006701710257291857370066594247475687765769637161571444290418879213203403559224866510477111890001347943002969461090266097620766953072322562727358583239394954059278654201154307490565521290398383929066807172549651135392018460929339605719461315675057894016580296728855015149711058739949409516478422811369697969966728169552491550876024996730085690617056895016164392951043009101479510544095208286822711094219056526977660701227345102099675643825254042710248767067883856808172044471554200798639647566487426008782306898147565024937408326978476950020802447863332152713431708999122423185089519571612423027835071902307052596305068421915928655007432776300648697947407617486814795129161778599907162758291391709)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [379282492154425413270753579483541830324775521207393832693519239460404344746513182245960279707412863954125846931940353,285799435537611493009426565084386632712,371650791369757828949642282123453797951884998614967247358047921998735160566944377854140516427704936748908595257156507005081461770,45615424231674984490500606182629258593264542051791841361009988723594147853852242458628059456433759780660519546518122245760014,4660951431707867745091552146928180968263224654523321553489539371352167593041253681745268420262070673087767569,568963797815950718191939231507629097291648580110509724176044922799920705737262917182167951462040328053803,591068576128544786375659087866684358732028046159895173638976561147663200482193400788297569395673344366865620731536453,353583409909824626452426484877882598480,46299132343069509056657060934256476892911150001278279020102162625554694951268717568506699583185148718113106273596,8478221264718500142582395318824947955644277584446102363646555519389658323035022770207051741242709,43962784309699362846336906489382962289028313927600192407089188735771007608850677480561489797308353120602518810735655610590558,4660951431707867745091552146928180968263211167965960953711891929989585643503735688999756592254015039705556321,5394877708606464097133002741862194053719373297293324297873790261813327540942851941916066993420785561030993252,2562385147830997682055869567607695887290893553453537937582968909589905283288563458493949949679039183925489030242628642162,1034939119228332536940192531521701245462654661216330339801231885860292958458185418429486441846,8478221264718864437504563808942388455738756729813202040891978623102378309095125433713139290056056,8478221264718864422683176386565915441521670648701149835673420585900386112044554680700258696144249,408844518327540551741076302400197163848482925347624340066763484181492762155466587549219731890330983493052369618445691,75759287204082110081238097808130728814156262161046340351969232727479645375722670843773858594522485420143109318013,568963797815922195709563173951975770630871038840081482562790865175136034242728101434078133883235666601343,568963797815901824354606921348289062416485743225789391878393478052723029689284201583644843275412217898368,75759287204082110081168838584935600842829481310944754406653766112097512489719671166968011684422743809848137328002,10220398796649574557562172334062130417797173446002804108284627859934805171994915000441808739013368125040207235,9247955383469784305901889582725160914152609754518175121815080222353535714946558105471710742207878790723511684,72302195819541390121977023433083706231206866564919938891498954302981578273580683813248414843321933165971449685381,568963797815901824352117617425085693928126478446036499618701352292937266809718375196537642345166857676166,69453588600573953168235088371229518385814320605345747601752610520792994698798785317521475285016487303,19535199401576875688149056852990640230983498100346197096187948989221340802911107362309138026837719955721685458867531528425415498816136584,568963797815922195709563114654663517485330431962335701455735615933408240215057771423200537497754767828361,68544527687103256957353854478220766987405774486666627700969055345651397161633094931642472391732425909667666961802,69453588600573953167968275352242305423301880576845400739247509706442295960283146569261692487813145999,312791155741088584235335640577111314366564154474308830271358534027276714697719092680544446050807970282348443450058132,312791155741088584235335640577111314366564154474308830271358509471423253980994031810633785512050514619753829473822102,8478221264718500142574252362334265796131532930241448327647737170438988811585987575418789392655802,103942740154346719444812602817755300047776765250721150623743306287821009844605676312603131110620328726444549819132249409384482633981598141049680808748495,11539956796952118226315256734464856520554204225673691774001613439319965813818656011974778879280631035442820698149849836506764303245878748,8478221264718500142574252362334265796131532930241448327620499958603616271363547739148971485013494,198366464039404810745767716096955504368406692113639175453286509239590115348122668394748890458605792447993457658618656013124766346928457885183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 246040886059217630528462399407930884049648821979921102825100169642699959304486230737744685764542817067054923362482755966721025591430377008887563318456140378397554823813253266535373596395242712824583990054596862915282637629088069847434385587198928997513135403825718099327569163655986646942829293789181528955587917469717060791090361990421137996414280311586737393327151775588520536818306797850542454247078370249580851711757679051643625018216422651994828975615404561308365311153263836771474580485760561469219388951535052506117381506897248420176289263763170430126603381337917607006536519106677077341211336212113785330670019552580602427963857120095052227985296775715081497766533282308349921521802185745230890241316911634227559474161290159406730783038714267139152670275381180701155429530564073818271220348504205532446317724589474218316126988777527488020102962763780896585844296421557968110193393470892697914156458749396719119044919044181935961109474062889947407984276174373107736626719047985206905891608896232029903526627519418444186788141094107486222761415385688240777746343789973931573990828501794963375249262294177229630902245693457748433809308640124817800894685903859235379340292516343927968584342971058890152674143879182591683763145322294055136642450960590654064017601250066223940998746099769535555424435623742845744955576953621971084132357279378939032361155298271455488528808271143579067599786199730032803850223663213661063655501402948675473911845706547116540001541705848191131456600295666417065883429885478847275055330086445427443543009938567096442718881751426920079882722033912559823254061818204440727713271089670432564489901797147785768357961451746278252403116958599506711126369553732583369489792177426483297899233293696153577148904192805657204897465918439206744143121974101324095081557454901963537213631078116647767611898631793390229773410357870158568704710686271093573904321143696179116363328150688995519874776035667354088041064454453245594950280318911078206736849076913795656245587216384433320643020244726386895751242846942072703272671664017082740263517646492165308290385916766911269231864151573171431385825410739680808439348867926777974979235148744336794246904816264310993467879197268374022195149090652782560439796155202235865042497700487698993598323885920795910988876447201465701930524825660281832997779510085579133048906990388952866650982859050909197384594866732769421273429062298697109446369163877391800567349842297519567429715139616059372182793776362392735311001955370854091109708692562356132776646147071489794118097633713061607942903479829214212829859435264325005753616023411617586925298886699063867770276273554380779316438338925864153902651422996694856880966148572880926149348629193630780680609224976534975697663205936185646540337550054412652631923044800827267992115677030419545969322335583716010299640640780832654884555678967774352231280413690962476109943666140894146572919150334649214560529929919659814360279508901059579981475931603922977643753240163196656153239200570665535803446517609902411018529556468918097853320002659930062994679866877517331817439924292520577882504143381480580257994879109651284501391589598360314029952768988977563633811537992532503125453669619017740572247260879529461979692083543752182094051315038)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126335341702677311637613957559082892479472353014967565650053321675392139451622024594696056]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 377 s11 9728 (Replay.Compact.unpack 377 9728 1168110400221532775056538215150059270765811918367190737755297017951736706192765838826003528695028055633004386178934582000025724566881125846921698071403542059743863184598507320579577494502550489085080675033013542099245884551174030247760728664715086604891653824242758404478643796260438337302887164447208915672729999648137226136989746413470346011002259753931507946372792610650939785992533618304475608194139051359137720754178606881141880787718257099466978433898530360083443390040995404220928493470457141892316038727813081842932584240601998456607906260928420044576005703499423183590473567501568657092167482804241474871246397467675108968495609800856088958574499422524710406201989199002522324474328246466338535936323970668050160755553515734364377516779790123892674673746875569909637272601375219931201683309394338318572706920036438927407836154090786178309415511441030339318603000181908810544839323455336887936797627567001462450728885624215674359428676897508602897733787936864288500175877829175346321762104612733803907048024215102587716053261518115475549056795768593091718533380018625109558787333937781063967431936936680801824761532907634290949755225453591892400995598270477565142870004805087727052097866248872878957365459374174626521637432006571890910256559819167859439913747753077588737671185421117884901125093789821021679596909056988440004343275778708395086277564902363656311281385262596025210575398004959855970928518879393603434039686744792251583133291491213341178231744641261267018274261475157412544975538784151148501098190975101504748960993050803114480736684827502295828044639472711836486094919145679548673276322833042621475092306138500442315107615606456541716950492567154688639388418147468464386467007173652649153587000558010594227875874508375678282315312588037108501061472726899872453189075442549820910321600322966632988709055979998304188802813929882158619345909129736304784852881108804954863410197869616112722417143830209363008669412365693596475070058328712741894369845053407398840396545924414578633059405939776)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151064761179411132397776339796443291132648035139785918418298074751565832 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 10104
  rw [show get s12 10104 = 33471151064761179411132397776339796443291132648035139785918418298074751565832 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151064761179411132397776339796443291132648035139785918418298074751565832)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b54 : f 54 = false)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151064761179411132397776339796443291132648035139785918418298074751565832 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151064761179411132397776339796443291132648035139785918418298074751565832 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=46 ∨ z.val=77 ∨ z.val=99 ∨ z.val=108 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b38,b49,b54,b56,b61,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have b23 : total t p u 23 = false := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b54 : total t p u 54 = false := by
    have eq : total t p u 54 = true ↔ (∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 53 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 53 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b38 b49 b54 b56 b61 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
