import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 37933755179011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 13745036271623)) (.fork (leaf 13745036271621) (leaf 18143619719177))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 25840603750407) (.fork (leaf 668530540958600925356459376646) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4374799)) (.fork (leaf 44531361898509) (leaf 44532435656719))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4374807) (leaf 13745439023113)) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 85218258313243))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 4342045)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 30239724199943)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696616160911966214) (leaf 4309287))))) (.fork (.fork (.fork (leaf 4358439) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 61027123585039) (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4358451) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 4243765))) (.fork (.fork (leaf 65425170161687) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 70927023349823) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 51132995575877)) (.fork (leaf 4309317) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 807196751205625974773244248070)) (.fork (leaf 4276551) (.fork (leaf 817101480593356630685620125706) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (leaf 4342091))) (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192721))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4276563)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391251) (leaf 64327672045589)) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 52232641470487))))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625522758)) (.fork (leaf 846786653651262990050518417430) (leaf 53332690018391))) (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 4276569) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718491165) (leaf 861672762837914890463374573596)) (.fork (leaf 4391261) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451415) (leaf 70927023611999))) (.fork (.fork (leaf 53332690051161) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124802288099427) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 61029942616163) (leaf 65427854876711))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 70926621089897) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4358505) (leaf 61030076801099)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 69826572574827)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 70927023743087) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 64329148555315) (leaf 67627683438643))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 69827109511283) (leaf 66528440377399))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 66528440295481) (leaf 66528306077785))) (.fork (.fork (leaf 66528306077753) (leaf 66527500640313)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (leaf 68727732084829))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 70927023824959) (leaf 69827243728991)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (.fork (leaf 69826975096895) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4571525)) (.fork (leaf 91818415939715) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605442699177659059233914888) (.fork (leaf 128106594902153) (leaf 4456841)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 88520417992841)) (.fork (leaf 79724190703633) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 87421711769627)) (.fork (leaf 88521223397525) (leaf 1030033819615609697566438064160))) (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4489633) (leaf 4522401))))) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945587) (leaf 133602945163315)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 121, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 135801968418983) (leaf 1084492905179650891422031331382)) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 136901614297257) (leaf 136901614280873)) (.fork (leaf 139100905971885) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 121510330736837))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107668906183))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4587981))) (.fork (.fork (leaf 131405532717255) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178546321)) (.fork (leaf 133605092925651) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 1158785629363652716749034913940) (leaf 4440533)) (.fork (leaf 135804653068375) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440)) (.fork (leaf 4473305) (.fork (leaf 121510733373595) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 4563499)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4440549) (leaf 4588005))) (.fork (.fork (leaf 131407143526599) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (.fork (leaf 131407411962059) (leaf 130307900154029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 4555247) (leaf 141303419363561)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4588017)) (.fork (leaf 134706483716307) (.fork (leaf 138005018599635) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268))) (.fork (.fork (leaf 141304224751861) (leaf 4424181)) (.fork (leaf 136905775538359) (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 141304224768221)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4456961)) (.fork (leaf 4489729) (leaf 4588033))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 138000991215671) (.fork (leaf 138003138699351) (leaf 10200743947)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (.fork (leaf 13422911560) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362435670) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 10201751576) (leaf 11678146606)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 14228283476))) (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 10201096216))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 131951596797976) (leaf 136349643374616)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16643981347) (.fork (leaf 16912449571) (leaf 16912769148)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16912449603)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 113263388508236) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2727947)) (.fork (leaf 2891787) (leaf 2891915))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3580043)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3793035))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 2302099) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 18321965080) (leaf 20335231000)) (.fork (leaf 21543190552) (.fork (leaf 24764416024) (leaf 25703940120)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 33354350616) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2727971))))) (.fork (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088419) (leaf 3481635))) (.fork (.fork (leaf 3481763) (leaf 3579939)) (.fork (leaf 3580067) (.fork (leaf 3743907) (leaf 3776547)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 0 25 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776675) (leaf 4071459)) (.fork (leaf 4071587) (leaf 4136995))) (.fork (.fork (leaf 4137123) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 20738064430) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23019765806)) (.fork (leaf 23690854446) (leaf 24764596270))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 30670176302)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 18322194484) (leaf 18859065396)) (.fork (leaf 21543419956) (.fork (leaf 22348726324) (leaf 23019814964))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (leaf 28522741812))) (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 18859081782)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 28522758198) (leaf 29328064566)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 33354596406))))) (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 22348824640) (.fork (leaf 22885695552) (leaf 23691001920)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (leaf 25704267840))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30670323776) (leaf 30938759232))))) (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 32549371968) (leaf 33354678336))) (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2302147)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 49 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (leaf 2793539))) (.fork (.fork (leaf 2809923) (leaf 2891843)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579))))) (.fork (.fork (.fork (leaf 3285059) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530819))) (.fork (.fork (leaf 3580099) (leaf 3743811)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322358344))) (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 28522905672) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29328212040) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 28522938444) (leaf 33354776652)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 24764858446))) (.fork (.fork (leaf 28522954830) (leaf 30938873934)) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25301778516) (leaf 28523003988))) (.fork (.fork (leaf 30938923092) (leaf 31073140820)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 28523020374)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 17517379696)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19262210160) (leaf 21543911536)) (.fork (leaf 22886088816) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 25570443376) (leaf 28523233392)) (.fork (leaf 29328539760) (leaf 30670717040))) (.fork (.fork (leaf 30939152496) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 18322751608) (leaf 20336017528)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 55 0 1 0 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 14 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 41 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543977080) (leaf 22349283448)) (.fork (leaf 23691460728) (leaf 24765202552))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30939218040) (.fork (leaf 33355137144) (leaf 18322784380))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 23691493500) (leaf 24765235324))) (.fork (.fork (leaf 25302106236) (leaf 28523331708)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 13745036271623)) (.fork (leaf 13745036271621) (leaf 18143619719177))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 25840603750407) (.fork (leaf 668530540958600925356459376646) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4374799)) (.fork (leaf 44531361898509) (leaf 44532435656719))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4374807) (leaf 13745439023113)) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))))) (.fork (.fork (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 85218258313243))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 4342045))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 708149458509379421723259224078) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 54428443107331) (leaf 54429248413699))) (.fork (.fork (leaf 29140078338053) (leaf 30239724199943)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696616160911966214) (leaf 4309287))))) (.fork (.fork (.fork (leaf 4358439) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 61027123585039) (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4358451) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 4243765))) (.fork (.fork (leaf 65425170161687) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705583) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 70927023349823) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900)))))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 51132995575877)) (.fork (leaf 4309317) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 807196751205625974773244248070)) (.fork (leaf 4276551) (.fork (leaf 817101480593356630685620125706) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (leaf 4342091))) (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192721))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4276563)))))) (.fork (.fork (.fork (.fork (leaf 4391251) (leaf 64327672045589)) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 52232641470487))))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625522758)) (.fork (leaf 846786653651262990050518417430) (leaf 53332690018391))) (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 4276569) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718491165) (leaf 861672762837914890463374573596)) (.fork (leaf 4391261) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451415) (leaf 70927023611999))) (.fork (.fork (leaf 53332690051161) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124802288099427) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 61029942616163) (leaf 65427854876711))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 70926621089897) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4358505) (leaf 61030076801099)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 69826572574827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 70927023743087) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 64329148555315) (leaf 67627683438643))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 69827109511283) (leaf 66528440377399))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 66528440295481) (leaf 66528306077785))) (.fork (.fork (leaf 66528306077753) (leaf 66527500640313)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (leaf 68727732084829))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 70927023824959) (leaf 69827243728991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (.fork (leaf 69826975096895) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))))) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4571525)) (.fork (leaf 91818415939715) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605442699177659059233914888) (.fork (leaf 128106594902153) (leaf 4456841)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 88520417992841)) (.fork (leaf 79724190703633) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 87421711769627)) (.fork (leaf 88521223397525) (leaf 1030033819615609697566438064160))) (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4489633) (leaf 4522401))))) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945587) (leaf 133602945163315)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 135801968418983) (leaf 1084492905179650891422031331382)) (.fork (leaf 101717107974313) (leaf 136901614297269))) (.fork (.fork (leaf 136901614297257) (leaf 136901614280873)) (.fork (leaf 139100905971885) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 121510330736837))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 114912858284231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107668906183))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4587981))) (.fork (.fork (leaf 131405532717255) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178546321)) (.fork (leaf 133605092925651) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 1158785629363652716749034913940) (leaf 4440533)) (.fork (leaf 135804653068375) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440)) (.fork (leaf 4473305) (.fork (leaf 121510733373595) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 4563499)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4440549) (leaf 4588005))) (.fork (.fork (leaf 131407143526599) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (.fork (leaf 131407411962059) (leaf 130307900154029)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192058063) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) (.fork (.fork (.fork (leaf 4555247) (leaf 141303419363561)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4588017)) (.fork (leaf 134706483716307) (.fork (leaf 138005018599635) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268))) (.fork (.fork (leaf 141304224751861) (leaf 4424181)) (.fork (leaf 136905775538359) (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 141304224768221)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4456961)) (.fork (leaf 4489729) (leaf 4588033))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 138000991215671) (.fork (leaf 138003138699351) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (.fork (leaf 13422911560) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362435670) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 10201751576) (leaf 11678146606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 14228283476))) (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 10200834072) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 10201096216))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 131951596797976) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16643981347) (.fork (leaf 16912449571) (leaf 16912769148)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16912449603)))))) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (.fork (leaf 113263388508236) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2727947)) (.fork (leaf 2891787) (leaf 2891915))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3580043)))))) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3793035))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 2302099) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3481747)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 18321965080) (leaf 20335231000)) (.fork (leaf 21543190552) (.fork (leaf 24764416024) (leaf 25703940120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 33354350616) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2727971))))) (.fork (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088419) (leaf 3481635))) (.fork (.fork (leaf 3481763) (leaf 3579939)) (.fork (leaf 3580067) (.fork (leaf 3743907) (leaf 3776547)))))) (.fork (.fork (.fork (.fork (leaf 3776675) (leaf 4071459)) (.fork (leaf 4071587) (leaf 4136995))) (.fork (.fork (leaf 4137123) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 20738064430) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22348677166) (leaf 23019765806)) (.fork (leaf 23690854446) (leaf 24764596270))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 30670176302))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 18322194484) (leaf 18859065396)) (.fork (leaf 21543419956) (.fork (leaf 22348726324) (leaf 23019814964))))) (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25301516340) (leaf 28522741812))) (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 18859081782)))))) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 28522758198) (leaf 29328064566)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 33354596406))))) (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 22348824640) (.fork (leaf 22885695552) (leaf 23691001920))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (leaf 25704267840))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30670323776) (leaf 30938759232))))) (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 32549371968) (leaf 33354678336))) (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2302147)))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (leaf 2793539))) (.fork (.fork (leaf 2809923) (leaf 2891843)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579))))) (.fork (.fork (.fork (leaf 3285059) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530819))) (.fork (.fork (leaf 3580099) (leaf 3743811)) (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322358344))) (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 28522905672) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29328212040) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 28522938444) (leaf 33354776652)))))) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 24764858446))) (.fork (.fork (leaf 28522954830) (leaf 30938873934)) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 25301778516) (leaf 28523003988))) (.fork (.fork (leaf 30938923092) (leaf 31073140820)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 28523020374))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 17517379696)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19262210160) (leaf 21543911536)) (.fork (leaf 22886088816) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 25570443376) (leaf 28523233392)) (.fork (leaf 29328539760) (leaf 30670717040))) (.fork (.fork (leaf 30939152496) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 18322751608) (leaf 20336017528)))))) (.fork (.fork (.fork (.fork (leaf 21543977080) (leaf 22349283448)) (.fork (leaf 23691460728) (leaf 24765202552))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30939218040) (.fork (leaf 33355137144) (leaf 18322784380))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 23691493500) (leaf 24765235324))) (.fork (.fork (leaf 25302106236) (leaf 28523331708)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,29856974738307892275596510602104837,29856945013238511299420266272559118,244597423605448176702958263867608043540,1644360053834124907879560590187592116539414,186104251986542214890497141950568992792,186104251986539797038821883895200616473,204715715923834479875035254791665913884,252573765106094788093570493781053444126,22717804197570936019325552790081569,2795589178279578608743152335584827031729545696354209435685,42512821916204311943080085215842342,252573765106100831984798803976665862185,206045106109574001498458168018311352362,24502874215652749248897149037776939,2341300876828104719811335405163223560130604,4536095224758256227553485590573,32886730854116157514563312765433374896712696565809,25151990491887668129870123727786036,334986226631124635566015799560618381366,13470597561010530488816491844017154292746227770,22717804196366732980586534314741824,204715716399240931661029344854877540418,43567269502090665129625028923592773,180786691055414826934773596026428461127,180786691055414826935007800800579948617,142012026954,140940972107,145237708876,3644650234838908657026756776013,36602664120129122504786,159522937652551518301818529339929432149,281815159004971260743622292214492958807,3644650234838908665822849798232,337644682622678749505226878858565652571,24989711405599679413259709092335709,147387617374,1393964739126586348821742998580177390014561,233962301564954217193286210091148644450,42269670743487100654289191162679396,146314006632,139865002089,149533528170,29856826167367962444069992996016236,3347527697054309484932488564846,304676315621011081083162735,146311647344,146312695921,281811264772426257750606996552715341939,139864215668,142013272181,25963385923326578785330459764068471,3644632100508856551023087980664,15578396065443909484708332898619514,3288099320137791868688260272251,3288099321908733349556975439997,30506011848043778176203174583111807,3268289863133344097525284802688,47868906886961167018766050741913423851651367800967,232140323415797669238149257,233962301564917945434128989302559871114,34388352219162156208268,303083537579696611855188474320744878221,249914984615784383621548223609961156751,249914984615784381850534671952799076497,212692057929625910616795628322530791573,2206991148294064896001969964121238533673771585601999573146,40648345780556591932503439260586146,212692057483959033993285395959386706084,212692057483891333409445134186775613616,212692057483963869696491774885640048817,212692057335377215059369014069516308659,212692057454248473050364189771362242813,34401264525765547754731697400451393,26936109646286007343011323707789635,186104252075671479867369263687937560900,43162096766047774152942870219264325,186104251986539797038821883895201075531,2308641084901010426155525582032168899842380,751328401830199965595201289394025873053751355124289870,34887626399937359663897861271523663,244597423605431251298635693903765213520,220668398865760987745790957904384790866,43242750948432238402841872903016788,40242836255903469238386607994999198,29858083935000943687662457752916384,285803329997958015855437189731939979682,30830530399284353119650688324735395,3208861485626584720714412200356,34400789148326948323602013210513829,281816538773338266188432059822844940710,5203588973214949310118247799427273348719288446522178532224147896439208,22068687928586473165191941049422251,1742373338559495512965968680212616543474092,29856945013238511299349896722157998,1742373338559485594938544453723869359903152,212692057454219458830693445273608262066,244597423605431250413191978365706736053,1644360053834124907879560590187592115753398,212692057483959033993321420358359093688,212692057483959038715741961816694886841,14693167807874585125419937874323473960682983313529913269292717274185165292892083229115,4912455596463784758257670164925,212692057414605377573507233281307840958,180786691213871151963536491380830638529,212692057335377215059369014069515817410,149533594051,244597424051106590845695162835050860997,34887794776707811614253449079099847,244597423595537402833829644264231375304,212692057483959033993159279775851745737,7405832655303098032860190200639126858159774909499028279755,40242806545342526425218438690804173,25621870883810175508440420613030503397703890193056602746794649074830709211,281815158995077412869076037362729095644,41657524977320113908159717963498964063937754141152,253903155380969617994779996591278756321,281815565128544398711162796566763540963,244591987919657472650655796081387278820,664826429724284283444435726586883180335145817891747138082429243877,249914984625687903935524994637622907367,4912455596463820795857493037544,244587769029903480873579303445681705451,329669314529129430118844100839923421677,29856974723800339286011030179058158,329669314529127012267078770800868200943,200727545010123037155373195676716569072,40242836246231324181125711494943218,212692057454248473050364196373801210356,105507820022,41945152189828673927506035142103543,372204367044940739490769006057225261562,220668399459952862018772237913366630908,4555904682500627811459051950589,1045448462894654156104430245669234943988223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 78855810541523672390712170084913690844958354685429286719981820140418931681840053039087174096558438326740883983948617604737178078219129886909021708316995718324790616849351943731749221248097869565616402300169222729636554195394921584247001667770678983378834715470361635033032912250280079105867158788858869760738642407225658224878138712283616042555158035612626774688060423558105155282634197671091537043813879410595128751657707276707908279112779013212536404783842976796136493109624595163402734239741503428805316414556976369088356898941583236622458275235375011590495914946556169244027786482053732696808049841365335909543837620656352046871438713518076154737716084437001269946965205784697324976425462371778036696067561320030800548037954155975473394745038080875256845374108306357209826379617396988222504038507064282356243600255614776086394385664954401401447502945727037311434832782365927165363306492926866136646947318096131876852463923578418186246921804642265248456750567833904914187904429580174065416071824921374789087572508725064327936575342554920221501185640028933967565952255783293792401607246709951815149121552091289692866908282302300820119043473743439241490584421339408875265338726644269789577826922760778002499167762577395829297936619096163425612087160711311615494572375588343504219398009083226965403027106906927169799018524921751313284903625633541096915018501542420681741368561925636473155047888207960111504804528297813705879832606090286771518551859520917150377802924357990141047728206880549740228941449506967188603063308226750244186108526215574541169796408763491779667545350322288032633718142315045118037752465336072501128845926645216773457894577200607237409630905045675137455516535031267949907651043537053089821593956864884828217346761728857293805180244676199219576938966958997188048086830928072461976954107305152039737732025320653253644393602667975874026400247431312138853704595378071848618470396531695979585933605592174876867565973093059390798250530834035130192597729881596084391576432800754027595904792484293757822646621284571137670598952645843898477432166089728660648183598525944159014052607959790532657850926041057976340006978940853850804910937046641259636710359105465470383487521107140716432701913048829770180720775800414900417366519243286851178001597213255635725287823880219814953654723303485196334864778514438168028689483119578504865719178497363209596541251070630267438907816253671962832243892626572222899898034353409824203309388346075029250609548318738760559185173467985597155677454854314765359317980352485970587946489843767922001864569848969406985434295341317483174507524514356987854785437466435051773856791610108258803706024202751322498887891395944741020192798757386354565295197797989239967244745200621648830195095664590854924455055336401959306923598154823048209099985782003556060660115356718439576823236816661876998061524822209993927564446043133095864869637960747673837263325092896783312312247407606067962348170050049179339104074059117717148985756497661465511086056998638698378073733645412300789277808875007571559153767111971174866313521925214488152659313003147640013382933554706656235573264050408947079832147082534236222429472695083109198393394638717370791744243833248688757612159432061000661477234969992891667603549268940493953316967411687074725672284242115419510131355406960876176389465819251477184819241163216665024538865900399719022938479260062802128581048092893132683202236951196719344078450661363446841469925250414371065797444468272322981038020065624435176370455819124239247736664530285661792850149437764019402511597897987393806)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [180789044280418483373714350468254405125,40242687689799242288995239051301384,34400779250852148744550678072136202,7400824626587726453383609529019373248620715716959235189434092131750427,180946565042406579544742727899314816581468133231014903823842081300251549405726,2911758290802529200292499755551,30506011848043777671793419247850016,249905249059177049409469909313231000108,289791419692923541869961864077247124022,30506011848043778158188776342065725,42837340469862738669863241236419140,43486615319706200879726026239840838,45434994447018386152554990564086347,138791064140,138791326285,138792374862,138790015567,138791981648,138792243793,138793685586,41944676733798531495709248820712019,41944914447302065171209562179834452,139867361877,139865723479,139865789016,42269195287456958222492404841288281,42269433000960491897992718200410714,145237447259,145238626908,145238757981,7292984839919123894204941468671294725926167139269072899509677690753630,146312434272,140937826914,140939334243,140939727460,140939924069,140940448358,42593713841115384949275560861864551,142011306600,142013010537,142013207146,142014452331,42918232394773811676058716882440812,143087669869,143085310574,143085048431,143085179505,143086752371,143086948980,143087014517,143087276662,43242988661935772078342186262139511,144159052408,144158790265,144158724730,144158986875,144160363132,147385389693,147384996478,147386045055,147386569344,147384341122,148461097603,148458738308,7454744519922027732972943559193412509967990005804316334396299352248965,44867086978116139380684467528077958,150606221959,150605959816,7562584306590630292151611619541491032662538583494478624320713793245834,42269848960903835281478738002481803,43243404621879115461828206064210572,159518069715737120298897820064782914189,42270086674409139736314939791774350,43243642335384419916664407853503119,159520179086367335981070872836359787152,44217594224227918884573400583508625,44542112777886345611356556604084882,45515668438861625791706024665813651,43812342201985809133755960339600020,19148456740462739700920826275926677,45435014256477161523720047385776790,44218069680258061298283212308615831,162184964378319169525456040610255344280,26286993318058866233089087030530714,26936753373896771997326899487871643,37159692081219635016118158491751068,4912451970867007620265117258397,3644646608061341711345616720542,29857420399139886651724736125899423,30830500683885788332523516058833568,30830500677841897104213320446415521,3723878398533908730527935632034,3723878398533872701730916668067,3723878398533908756916214698660,5070913132336810622118589895333,5070913132336882697304813867686,3723869935610413541557664486055,3763492480381300689683561190056,3644650234838872628229737812649,2674044787859293618926168249002,4912455596463784758257938600619,29856974740725743914825768683082412,4674761435005335321266384278189,2753282622960706511864854680238,2733473164185317259833700913839,4991683760158784831759117456048,4991683760158820860556136420017,4952064842608042356492755145394,216680227991626146631373964474400740019,3446574989898129970780940669620,3347527697054273456135469601461,5031297842006212819711761978038,4991675297235325671585865274039,4991683760158820886948710453944,4991683760158820886948711502521,3565412399737351657696087249594,215350837716757361802056456785755214523,215350837716757361801984392577199215292,3288099321908733349558586053309,3288099321908679299764377227966,4555904681762703998716461060800,4555904683533645479585176228545,4912455596463820795851050586818,4912437462133768681051288769219,4892646137688395506226247963332,4120135278462438790265752261317,280485769175771770241790212776003834566,3406956072347351475513652417223,4120135278462438794663798772424,3644650234838908665829293298377,3644650234838908665829292249802,4555904683533591429792578015947,4555904683533645479586786841292,28559851264043388645279596993843918,29856826167367962444069992995918543,28559851265248772635984480359682768,3644649025913053013600563106513,26936159182022499016046890506031826,281816538773338265745710202053815702227,29856974723800339592255804840252116,29856974723799454148540266781774549,25963385914868820504593912849797846,29856964829951874714095794441851607,127618220558289149248935119683593179864,40242836246231324739633639013782233,41216391921713714539212265485669082,34401264525766285732600836907078363,40891873368057206489992163032306396,30506001937269170889557269914817245,30506001937267399876005612752736990,30506011840789484866328297576567520,30506011848043777960030392737829602,35374939035030261663501614721929956,233962301564954213651403246153889747686,2896650335649181557428597256690425469670170,281815240302981611722361493741374804763,30506011848043778176203183173145375,29856964820279139505146324918506284,303082807254490927556011996220332708653,2896563935180329289225474785376220488995760,2341300877963929563555027906908830953804721,28559851377683448706738262461387698,489426025934074894411157755535779537903661496401277818880279393024520460211123,1094464413504470603071743788869746185475006,115932366067927437691576499519623116419305772613404185593405899778399390510519866779081849079864005571,244588336937369961579110928389862036421,4708344172959608991269256343651826341682349309399778202572,37321971167508361692587715123876813,372202987712335879953086845153663128526,496661706376108571229847609697446048042963530690165045215941632020358648861648,30830976061325863755319075576910802,7292996358853225544331586705660865511954156554528953438890720334746580,32846388303219363269264897241639921370566334589033682339111870467224538777716093653976,265862395022569459364706811967606887387,1481023850745307100354381416260042961982428,29856974723800339718400574065513438,303082807244587407241764982834264806368,37321812696675042520708286523020258,303081428020921273522829946884962128867,37321812696675042628810070742701029,3479275619725248328983523385117586881175983079,244591987919657472651178308204752180200,1904778086422458849949378552017490424448701061581767643037218153232514787802452969,1742373338559495534726633325204943794082794,353584951541336113086410922290035364844,154205133708928509175290567495198184429,212692057483930019773614647058216031214,8478221260738517713478590089828030988538709662957145165100297585902597033238496925745383441798139,1742413216941367032409762496212689635513343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1378965575950985234408802108316532676985706459665853386839116639346409191809108780184256464674024442725182800135121531754252630267580805049842180697932156831266015031404793398555684865306598255276026744921208586015751640197311516649079033852474578455814522902554155363159426487528659649089079211143589309128786128527576359053764178103012707690733038355186874052397367208888899083952266794904747347894803954996313678417773436141103077049192688523708311010662334800576461092646984018047486302015779707576831777879870771308363270608458879868410256355685928070014264386025947156244920069456531987076673328915169928837788542438988501072650293826029151661099140088353718518276485170946562920028963718502281550912776250015524712473165279382370864944984633439598617522084570524181798727590369611289878071796463819655357627591643757096711209328599617913110258430928550543822050868063799865356382586914052891418593632284105469835020829580102483535257937316519856332250543883292538866606573647629130333271698701784227343471855982962282683058802673679724156261674872176880817971380655393430948495921082406777408727752774359970072929423903044192943042532996931993011021981732212180282760375302338368957254292460524024601758624029053083961181855569457272829135325186722750273273349648639134871084047449501328954725593140716425885662143237961810543991696923479020258184636219291934935080848264162927610511155353498184683254858814916502805125760690121368974025418396530365799304829385408919076136635779719257501536659475840381671646113988720740099421519160499977567796735807716900689710110023881734921552244033340036328719373554904839525700950240368107756787270508790672460259934826698214776423650190282099836662051820591256735392785814576899181417877744747021170164331776484131352255581933781718041700757799094794957250423720371560982531097574760222445934137227504219658092603552344169843181839121530653712607634683616624730853812872744184573171752823966506502475002942371132532251362937304805262742187503593918685965082375296437330228853622417596582302611717284724775957291680458433992283576277515854981732635234958055118549419192297957086161254883976439061335492660548202552617221013638560680471749913823717786150721930080068702185836237182938591046400214518864977335410742221825431075355913922337475767116303307216650597933940740523576007982982567004925145688129963104218252019325524432284142807916098101470602158659803872180016834314805265137562219005927443316452256311161595620937938296051334061390699200404997891383388188616243061002557824607236495115952808026689408950299748687521137666612097340554961649930451582298363092651243813561996837913494411763763716612583091974476758185003778910703139660915251096296369038441484685428667346266999515196815083770205063490157203196945924454816647031042689113954681537551496729696047661871099289951376937367423897060406924596849220036088401493644189188846742916896939694841991426379633823388608471655625010214559731761220802278794923627285489230440648099911554024007750148212584182585570969958345542769830411764857799283103617446095981524017956395392618324907639027592827109140016774209694694457333938801282205793549954240297717768030503490800714850909758672338605275222125467869262293705030731058867904616725092984265518245095234874190022899310623394184538768479661533827309809173019083714397799889296796527898327363917866246371763884324544803240654578708310404725199167273134863163757393063528756795486153251101812644233391405158086736897332386640130480178964355573714665326936292851642274893376013600476717206140522018138446869348597373074424520694608822287109538297802394245923365795389199822984524481177547557237431503180604631324659861758503492578531620910485217104)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [60627649704114815823956007043145269536494571617450578229430653708768154646,233962301564954217193286221088143971352,212692057483963869696491781488079016985,10544838510015920506478571170457858477467634376103020467229,3644650234838800511252675728416,233962301564954213651349218352329397303,212692057483891333704665118957916132408,10544838505996790878585371873455051089480949450164382471225,8141604095638547892120304075643675190909192072249525736517,7562584306590630292151611619541495685285091901960031929639576759997511,2236892295497018952094072312714422292986640717897874116985559603571530791759945757016094970952,28559851265248772599960081387230282,40891873368057206489985562741314635,26286993318060046824709804441834574,36997412994932088985341109347816528,3288099320875715681430851163217,43486476661956663344217073532376146,281816538684205374434173162794622653524,34238985495089327422093531833013333,303084186616800300898129499820508058712,233962301564954217783582020451196474463,4991680133381362016668612301921,37322139518890485843187749662102628,751327671079381300143742187551609514912241527158019173,281815159173344405303593612030386639999,303082807254484882779267842521732224129,30830500677841897104213318567367820,253903155390880391863926667976828753062,303082807254493345407687254275701085351,1644359384108484352579628945579573525255336,269408099156990343750078204944663368059641247310124201,11240909647793338245559957897831933917141210283,37484250253795169763518807280129197,353595011675925481313622101479824364718,47489730822237565450709589855320293242477733425583309436134607643176473784,37321971167507623768772758745552081,664826429724284283444658734038868486566561175074473621697489048798,986041800147833662239665238299103686388072588587947816972456120336264741221666068549375399135,2236892295497018952094734947763580854986833941128190428973418809362642512025419062655593256163,1742373338559495527473078389485178050319594,303082807244587407241764982818158679290,30506011848043777833923005833188603,496662369038129199209676048626351172214377494412672329644510176921553061057799,233962301564946960096377471987784619272,30506011840789780518643240049317129,4555925234239507208155616023819,36997412993724048717548217946084621,303082807244587407094082820692123063580,212692057483891333261871203593506690336,1742373338559495534734897628679552258544929,34401432955729326045929113350575395,212692056859965926241804784798297756966,30830520495764334128664042811561257,40891843652659379770786331343197515,40242806545342526317200218160272723,40242806545342526317202417183528277,40891804032532165086738498650346838,3723877189607836898926196954455,229802647082067622482990594591715096872663402556797501116586900226835975607652,156864157617870762744337563727712851301,233962301535226727747097546739365713254,446096283949101959950210409,353583896776798888393265819896591226219,37484091780545179634014868556158316,19797969284462789248712895581132141,52093929536524157818225,244591987919657471765212080543328802162,2337505251030925999026462627189,28559851247114885305742838762870136,236968727547448260767086522290024252662352056466834517009813837181,28559851264039846780347651235779967,307070978079099702552186973643090630017,289791500574969112473386972039515608450,343615741612568149783125404800753407364,1306811908981823939915056647300365981586823,73927782008691275058279739738079544159900787263544428011197836,180791640716103037802978328794078909842,281816538773338266188432064228407645587,3644641772358171363418626856344,3836087548218650282393803440915119821295818138,212692056859965925798992848436161451420,285803329829580036330057194135986017694,303083537579696609788990885333387449759,121319087369427989526499044688662689905019254314401,40891873363220765341772897511544226,7400824626587726453384705967474147063770806363440235819449596408010147,33332055526279881397805175042679736103345788902040483647210362217106455792116057019814,33332055526276568559558715572061767420531985170917721310369816701262489942327575483816,212692057483966287548203085933189698986,1742373334908651895295463520217660850083243,993845963730354090201080174089524756296421469681980846,303083537579696611560004540344373089711,212692057483966287548203066141443102129,40242687689799242252957645939316147,30506011840789780536655439535543732,29856945013238510993142506262533559,1644360053834293268931615558167771929417145,22068687852419423748623281525495227,34400957516636542958292661924271548,9345978221269749163822756455473297720216860851597372177239351875538105150025953281532991536993726,354244615769565360657607717522465985989,80118622589444612743270313104598419006657282821921109894855655947900937374297553604668358683489832999730444080583,9345978221269749163822756455473297715797732163086885136210897000440915387092587708232110170019272,3723877189608053087101741962698,372203474579310141894088338353777874380,1101598098692527218811876144030529353169053120180229581,29856974738307892383735682780534223,29856964832369726425382651124258259,3723869935610413561348873786837,76562253588641785150036020883237254924016524096291659186651294282961277593484522289021466579570890199,353584464694173729691511836379152717273,244591987919657472651088141645614847450,134472424156832547780891244640526476868786043491803,353584464743682867896637870471059150300,281816538684202956582425836142583879134,281816538377193826839723596556755277280,30506011848043778176200975827375585,11280538133259982205459231384879490819300824061891489928674,212692057483959033993285373962979153379,186104252313394660267135303733100156389,206045106198746787804854419809362548199,9345978221269749163822756455473297715797732163086885136205452482570180371676878566608022525810154,37321961263987309521768161523144172,9345978221269749163822756455473297715797732163086885136151003980143754124270002403050835031463405,30506011848044368562078928765490671,289786957275600183955413381805773592049,34401264526974473574346300805322226,350936555684355638941192705867319154164,957909103716947191414602269145377360262650145131468280,281815159173344405303521543444453660153,212692057474045842272445419133804221946,29856974740725743986942745207379451,1140866482088592427224457575131017787572965351939317033228869262749129133721446783086277793278,252563623901301424001009853843788961279]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4735629860580369371210383744919880657135066498759316922036142610208034725321772427968025803939147095395701162707694269047263339755171182781212075133597807122152060529395180988509839204383771545656998723467922436153119321877008686485235382539636936420064203435074574772509118618468007114136888141529602213279712272942489642585680740280714457344962773680881849244923276767607188671523923248217494823299788023651947341201778024160328224104590554473819619377940359920853706135905202109476284157944973706982838702547489364972219754190839728343535674095166988068094875887704307338733278537841088431438194720181310025622941916153147580936366179736188049322986376878073954980227071998188056922157846288563044661995763256652371872609237432634836007037146126482226952445962040627038875843960156735875810106627464797771489558351533515923190143705208241547468686827104532331698869367358451080691017435836172860956151701765833177247595324575218862916146892928134110781164864765751782421288489100486544466683448907901662144806844274573312277009105745950338680903846363998540649301685433983073471517710842802640457391374875121872677595647760183846601526863937466785576868406509711116924766989066331371707547774183106073999537261630200091462135950384523826426709902096707231490136519045345839438020792460539701224626620937630812896718045501224116121197518917022922511446497507109115698646916704746296932351853414695337036355906500495985090795972634506943245457822184937783891295905644344699926301010286829297309778025835851147847525924611527774755105445648655665136063000529853394767069840768895801941194565418930688459012039406513878723611070494546272008980268494245048958935002114887926223342029568816827928309731089343416978107621986526305197016214465512137940475217731793321401460960553861977802182812832824121584298357072392281371618167864484788462842031961905299011666159754660419657640083438951865069581634087054928763448739695674521581074262758032023999392367865339834494310428292720036947420609047938728103787883178216450973591107938062689263929485580262071341060567274446428661665655125154025973641791798011093132337770204795116553191732888203677067957532083376077423193413880238181880406438219406618058358717720821029242191834711812038754338972069399695666480511433374280615511412323864135877449746983485673763513319867593328588034799979746820596916790707728092302191531796943328411494729443621632652151889482810631169480615148836240718558525630991464570092860440463989079756401952065154017383038528926751144167811389797698121100343129464663425554743089938760946773882651039587234175453686752360594771760637903091984361485190498340233227094579221725733930730131518322866548303273603264757499978024970491126298219237966278659986235264358410988765562772763608201003737177368865375134784175801542066130187917032331382480608507861865645534663457483407879363166173550350402263267659915290953758789966621597111507899472086214442782203688300366788518145219776236429518089165578610815896170627843434946640728026087065508313572729790460072017409847532626343937379796469426549405685505059966275782347931251958877826704699482417993955356020688299242162838862286942483805696157955108096012067489694000050814180285742409193393875602917748694898804115257510606118403827454507861410521853995289865646931148685170055803540064282865516761119648795081084766190629160305269594993212103278686013041060732997937641973258725472713650229002912132)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [180789044280397931634582743388680099333,24502874167286566609022247913330183,40891804034951787901624815785350666,40242836246230733993472114470327822,1742373338559495534726633325187351608038928,1742373338559485614281357567540343969158673,22717804256813466701143979221194258,206045106109574001941288112178397484567,212692057483966287548113007343840957977,4555904683533627465186666747419,3049095516376232303599166139747339716335133,303082807254493345260005092149665469982,1742373338559485623952764232563559632999968,37322020685109933053746711951349284,30830520495764333570149508827223591,1742373338559426193159471977393331077387816,289791500574969112473224703885473125930,281816538684202956582497904731738084907,303083537579696610674488624275496637997,9345978221269749163822756455473297715797732160093729782957214470505475200549919243664694548993583,12383165664582181537008496016165275401429195783952975566443,814236913868562613425791582018472454602638683931874924,290171713245603732843435630,212692056859962299464381969707792602736,233962301564917944991317048532981880434,170161630516349590461506159492251129466,28272909946428217615450346815218773164935089319110419110176411412312135295,34401432955729326045929121403639426,2693930422095688636439908980357,862308671051121093206382217975089336788492227214736264687893419657,1034939115767553344536822602354237189635048626426606598138929591588802921614774851358993520269,10714344916157796494227842031455796325410064383851264384330237396432961061322179213785373721335442,244588337076025294740818795960720692887,212692057483891332376283350872844179097,233962301555033768375591571344690517660,36997412994932088985209150772516509,29856964820279139865504664390112926,29856964820280025435358374872520351,244591987909753951450929009756027131552,9345978221269749163822756455473297715797732160096287678518598219560656228672985367821040975189665,76562253588641785150036020883237254924016524096294654899900109354556936838630541860480541933231511203,204715715834672573900997489475398571684,29857420400348812579478538015905445,206045106109543777467506034965490144935,40891804034951787901631408023180968,40891873363218994166102640828257961,233962301564951795799818071074105235115,233962301564954213651331188547771995822,40891804034951640327678826399930031,26449272401929003310474641363015344,3723877189607710771739761481393,2901971893276794588750624522022908462208694,2901971893439053865579837921443282954589881,233962301564954213651349202946281674426,252563623901301424001135972225541379771,34887487749443295939750941810955965,40242687687381390667784777257948862,212692057335377215059369014069516080832,3644646608061341673967591003841,212692057454248477772892826422217316035,281815889647099267244372945263656179396,4912451970867007538901256017614,212692057454219458830693445273608033999,4912447133983083493446827644625,289792231296310772607553017854593472210,25963385922126507492925610729969368,4912451970867007552095396337370,1742373338559485623952764124457377366808283,1742373338559485614281357567557936155203296,2341300879343272075559443289259857728181985,40891804032532165068693313815287545,281815159173344404860799685675424421650,35374939035030261663501588951111443,1101580558531969597292822901474625625909551850305492756,134472424156832547780891244640526620986173679900439,1882543286221689388043218714799924795604466082869035044458442168245941811068114746,30506011848043777960030401059362619,180786691055414826935007816193742739260,37321971167507623768772767603922749,200727545178482882498184913062997464894,303084186616802718602122595749840820031,26936109651121710621469832621758274,36997412994931793837440328041502532,22068687892318255800852101250422597,54455112777958980425542,27422946905149826026989546490664776,37159692092101738334143883918808905,19148456740462739592814643741038410,21905774902143333542426947486848843,26286993318060046896774012997834572,203386325559850936588295129537867519821,3288105366537777359709937375055,3644649025912980896623501023056,212692057929624709955171399711740401489,3644646608061449813135206029138,212692057929624709955171377717749520212,9345978221269749163822756455473297715797732163086885136210897000440915387092587744263108628158293,9345978221269749163822756455473297715797732163086885136210897000440915387092292560326930817193814,9345978221269749163822756455473297715797732163086885136210897000440865863446092047042788978693975,9345978221269749163822756455473297715797732133153138637534269507975042693848467011220284461127512,9345978221269749163822756455473297715797732163086885136194563446828710340846345727075385295869785,3723877189608053087104158898010,32453905642403350847595833983244124,5546266388730122256313482352477,5278687557543279717963870377822,5159845313771883211573554452319,5397655544949697129464526444384,5556111869978225804651614345057,5437269626206829298261298419554,5397713584015876623325587445603,5159816296010221388152397010788,5278658539781617894542712936293,29856974740725743968868964479965032,29856964829951874786153388479780713,34401432943640363051731204000978795,3723877189607836898917606004588,3723877190198438927662693783405,281816538684205374286563181407927277422,29856964820279730161315023095764847,9345978221269749163822756455473297715797732154107419076449834788315186340828151091346934572619632,19472222495993072064118043697125233,19472222527428980513080301140252530,76562253588641785150036020883237254924020139903086595952244555207465853442125778191655182823961237363,35374988619123491063346348387080052,16415090839457098117784575761783014996336187253,30505982130228099313362727255840630,16415090839457098117784574728765346868600805239,5308116408388396331776202835703656451886126968,168093117077052328071880808247320090990790454646649,4009568884670332430330187627041456787805845775873966047478859345789188881280178042,1287211731689061386545984753071077159515751818330380155,993848156205877428237179536917616913653569662451259260,4068680742802716160085801000840681711018998306777773405725707351476604312836675453,32886730854124797821054468377034102546341315057534,1287211731688832716795413882423629771671471279035389824,904032306555553959089378686600246694100966922827077505,10715783570779603916403403521187364887877910280106299398019,10421544426933353255598600891974505524623112368647047780228,55635704398676391729029,330041766593454182076880774,27422946905149825990960749471700871,26773830569670458164952863059580808,3644641772358171295239509677961,25963385922125917197128446701377419,5546251880586926886283386460044,33332055526279881842644295050665292715351225611088751963014923760997649113516092200845,16772077008469367557939073700137227937635112846,9780047062377578243851288412645752786171961098579066282991206805142241489233474486192168140097896294664738703,233962301555014424824607952326395205520,1393964742453347264451751294361870625445780,180784175838518508550489500568850274198,1742373338559485594938544453723869359675287,43242939167307185580800907216590747,1053717844979177208324426795761812552790788022872184732,212692057483966287548185053941956876190,350923899094260177253269396172833101727,244591987919657472650655767493278603168,219331625674938510949800492043285403553,388070205934956382462777252,212692056859965926094230832208621344677,29856905399157844589200000361732008,32846388303220136291828850095527536175376147419141238964972410626134944922031373195180,5279133646005376947520297605039,126335463134299034088995204501425188451121654067724377021503485920932238641762504829671344,76562253588641785150036020883237254924016524096294652342004531631937600828624818125191032721088026547,15700944276849499767464787981228489605051357110,43242770778445114142980012639426487,3495972896744041673226151106488,489425363366425601311830628604974052652742504154937376843270574579521121982409,32300286892856250663133453722273292742678859475338431663748352413714125823588266252234,180786691213895330479694563797010487243,1481023850745346749501718801246537436633038,99063207887,8459211355374218820612045625276885445390084488823562361604905387100789557985649592923567930419417337517152236,366252525989147213230277854272857006883158689519548671465709412784712019077397836578456872492252837656087412686482852544629544959]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2493081603857976844803709158056584127674672050992504560950201044804036391847868017107967080486689998194215030770593772127694801524411243658853057212899616064945140723814420102297144372629271418315828639000255318495533440569076077514119731091248424635374727997305801130008333376215435570690390058550407808959252314114442897110387379498073065172079257659540276449097413285775984538786669182225107918693961525733534264387592459729640201835570533806558418852953828388105619391056257449770950297566461523649458146347833077260388048405096411593267488389656211934625110135960892155680212030474001835744992171964059176388972485398799349914173808354109975929892734808380449122061245381253430023788179772508728487592111391015105465858571196330547865583347363477468835660871001958914717965950084909239291613910297331003373243843699096801561854636182590709095813225582520374195309379823793444157320905398469573019653827001186320673883278980424356373835539642840078410204841487787195253951593870797830968167495384851753400762129299676813588207402020228721199865519734494664554553318919633349694529051408064590463188216952055790903357611883615385094217828916651208109690641233254652314592825022411145149190352057748822447179365522290704301723466905036577466283898226920170628544287371851163243266041575418517122221450353992508512806456467861450474246795245932459815945911393865733674948075882149308602813460617880505368989546509899889476724019719781936910878912850778344635367875505326886927144577352791119904342352846582879410705109304901064973110670362796436750730946381183869306540995617964696554603754400044530029275887121440122113033584084709077108499284991142484542884944845604291453531661450612197643996229328646367369235638509187252179584703568853506678751681866516141291100359668519410707706112399950726082780865997007884961721437671562870901654754553903576826805125817487457968820096996682366713803702798682875250472374749829844819533514856272292181766101229450097414438283767059024881538483569991781642355922413465510341541271603301841682124608403136082820342867659640206259155934046568709517033473628342975510145970389664845795935950415423798926990300703970177935722196869256255641793668445445341210858072045748431546688248868826129860185723975495378251008616349643666933844333638064941258301929151468412753786106158685828741258471830169945276133327220746386672598403595990322049536044808025969902583443824711132339928278060679339934401782502419237343068711275143410240582603899524115910973690600075677246098519005992134787268404931543210813606056192240299101440874128099740735604975914503025220242183090379565895149392175978257680359042989867692945082412413457371767248705499587075141362059460897930648202070301384628308405489212882479206357535651212983188818824737248371233257911086492533647482086076705931366908208548901923041773243658937669051758805281596126011827002171386403779263230716569611643450920163292766099161672773931075853729733604514960489286269671877956436524041638668221575729659973227183304454506020421862394770192143751109346552041893541759089142446738595705187599094374673224987202740799084315302629741720042822048921586205487716825090535142203202751639298586471599847896902182174301833514555626020826063509537822513600852271280780674133833107471200432360836814112919631117989227048146174680490652933904448216989794213005602775245059805480724043191563809502475705711513067754015277118299419154045272304621222218457643295033937123428878190461416804588742228424756012764065685809512198375004462528636801961151829341202968401416919770811290837115064616729185646846821259638249301387519868209433828814385288700072560848)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [212692057414624720386747161535230548088,1878273505521913549840723125039384133840178601947137546909230740408593419745821981573646489721,126335341435868814674984889331012113890355888789623744293357652724945662283892510500690044,15421794589870472916014361741786586079122478073964318167425469574625060301939398514815,417058068736480817213649813522904598908187651932116504041030296756982032930949,40242806545342526425350395924060294,126335341435865195619800389377888654716725615481398266305725336656379405390018809029564551,627197981398153503949095083075479592040980659241023594789599008162729208031722589511980695707997171718280,126335341406231468026126708693834504013878441810596879206355844451188609882518670563973257,126335341643375476698112259278755498202048600621248458580404581566167967751077209193945226,126335341495170649393886843756246227467868445090458358361243124093084952140301346952812683,15421794634204199775507528428710641925482940391624347315526560767133171248478472476812,15421809464637879123645870413263206241338888411219102069521926883286548011977279641741,126335341643375476035544609986861374608312037842654015145098120237810858455474883709212814,126335341406226039277836109480561763386926878818742369720971366389267751731404754378659983,15353441759799008865243589916312699594247179833080290650017355435978000675296829454907871749838992,125775394896281438524403343927623652205884112961869328341490181322297590096804346163764079150655182993,126335341598909504737876740975954664266247308071302948168417230122298399436886893446404242,15421794589870472916014360938121404520396506529113403577368928738020364802903479785619,125775394896281438524358879765356522786841461703625992184874525648185984120213194451505040508873447572,125775394896281438524403349355377835205080773441759250623735861944328121298705785513338329521583134869,15421794630584813563309008129559256995211071811951746552776855331421060945130540865686,15421794630585476130958300023682850731773850406395181859238183688530356547456025598103,126335341346936871085541551292586138230053302250086918082513383474075980871941525466093720,126335341554439914053996673444748802539252306431372208590973590301350228307995555251984537,135618023157807479893190771359787554607948015332251250752822381327318059386118363293363632792064333978,125775394896281438099444529180999600941448481324114489795709365901672601024871820882953017132943775899,109371014460394425017673839012705784267774221265714961476364772678389531990802128174163120820611815580,15353441759799008865238161720377494282989891587641632695976575002565368838318929491534295083358365,15353441760795537335605070363937041048661867609432951157991822793505363111224367468754763356674206,125775394904437041853328619421080017262275419534273549832260791016307014581625836916199176896489035935,1021393056021679296453249588839380401096107032858704733388089619119576113914191067546425655626511289522336,124681769533887942965766502677658770277461717333558468000445448117930979177865211308305129066792589473,135618023157807479893190765932033371608751354852361328470576700705287528184216923943789382421136382114,1021393056021646703877810399324114824006673717904607817571419202827122166752099247485469347048151828240547,74375002863858773225663518657665678663528784369684881394421407027262932022675535948114058027389261988,18690921503426159525454914356365972180087170537358240008792015354872831468257153517139008054991013,125775394896280941201166944091864165655496510354160752069456465114969456836313425145153192297314228390,125775394896281438524395933233912463969377004418828772315387572043278989100705820878387572710358227111,135618089919629541694127069234410200758088887606182286819450674314497631283737426744953243318473562280,126322207577478186273378685937335641340743513137038706070403040505885693626141433779193395930208508073,4640544229083613874177571375923889010541763576785307062846664749523070294392482070788700781358435703995830906627303774378,125775394896283925140622450852518856132324273637113855923899723643004335570790705868942679102812428459,125775394896281438524403348450752138038547996523471429666382029704521499057554250389777172775198365868,124681769533887943026385969092553162806797996204055490930986660065984505275144882714091137999803881645,233962301564951799341646958827802237105,281815159004974887521045105129060309172,233962301564937288689946673336139389109,180786691213895330036846605238414874807,1481004571746467187767210688394810408147129,23775104400082959822357545470769697997927323837,76562253588641785150036020883237254887815021880007763035839722676114405227789866254112502816077617361,150108559209475038169678409266441137210729057104687686162902590410243314626139526142111736102041786679,23775104400085637417334250770864165521748760889,135618023157807479528755073153531329855127825122199554564941203448857725528738975730562945628246219066,15387285077003681827593689189935636655375441842685855931847298082780097541957360502991781718235518,30830500683885788332490530710002047,36997412991305459100454209546623361,1742373338559485623952763962323389245069698,30830530399284353119661683441015172,25963385914868820504578518881442184,315973437088509279532593614363537298952171872294859361924027619759,23772953751053621851310127175548314424260532656,33752148201164298551842643976755634,66696020751470984332238641286424865389959195665997090630244787,303082807224774321836418643356385810868,40242687687381390649757184340433334,168458403245274023281769318819025802646413811915194,36997412993723310739679069849524668,2896789904101862098233505382737173859178948,1021393056021610028775255603448664379356880090374695639588406540262649549064439318835949179979533220157893,719027515827443476581950216578785807740530830783466422916600676268348292868789914153445808498299640060359,27988359915708322869486623216150779095600049724656131711821116248100716998605041867216,29856974723800044570458016686971345,92607651752345516469835958158925556946139750302158867686791639,68035051192062742141400,8458991859568465378862834120395804990799859893143997309944611362981914716020069347187925681924593986719291884,1234289464718820301417336363945290983238816227036100636820078114087791944846159822347014151725770585749041668870156454976386882052388596199970083102094078429352169558737065074961980175068344457727]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 79037893394016778438100583193343401106772441335438814508085583507195011434410282587414586564820705183911061967424846783191053366676660124004642055181663556906508561274654261700692467070432587812717206069007440988637425388376689991983132136801404355841575884442905221844489022535971136413871832253005698215813038420947833625828985803726491617679131628534684175515090753594990325909058521525774730453517300529384649356304455145247316693349458419213780956244342497727772046425378028018356004118420788906291369828600785483552127502370901610356635635205760520344869962468071632420808540052013476110344840646399263232039977396778723758628849521270427272389977362773722703439656525950528005909166584612165534341486999368515001741677907927021252159726312167413846647530897840945012040357695072205923344165764449997814584570901894208522774161763676340219481093395819531377347038571771613874822962199769226565756788086053017047564604241381341022385716463032292194439709828677668993152324716271076177621562760264048027910822056640588782902033202275823686874584303238356885289634246934816052395647396598013662010555529473652120876199486650209698796684746475367635708218062031739828581856019603990934075606610001856565272238621646205640174279610495938414329330626241779566241196527379955999344296066926397882357222168012687991718218868361472112111391638823396562772498812641804487486467974829981322077009952279066866359580840918920016283867522650144741695121950787741539377909360665829429855472703113808590047214834321486690207086909474883900190872424017404624802944193020418015847849710585720562381224352793057226924374022557064711468434569971964657231200267392932424585049025268741860852330986505438699716535594859192798186565271715849491618970573836098724211002422744141969501813676485204297875244362457684179269861476028033231753005883278377957841714080326797740414259193561990483942882026782876929152644260436705401534333520311065046034304164876407110539569886747881493734784944230245639570746842899755076149380075176263437961248070639699081850800966858603451367863829909201402592583144146356671469274423932875428952672227773660322442935569921493622787710652268287686321715657337516463581564282036722684051629726577089823301696283018991449751765156266558780968464847536200254462580357224711582048623412081327220783518809127207164409013547936256508656256216576514527314864781763752321596450804881830608450446003284216747357333625402603758446636311003750777694331291174099464970406402873304501313202241074002587283231208249191230256612973978191324038457487897733413801498846546780866760966232290416949173134862759846788276860637241012409826445032195346683261284489030862519028134612806907406536922012913659905235665324669200644295799535961007103585045274900447012576500811244204640055722905630345681774579851744391897534479186743426390481190916392681580830026367312734649615141779598494675276190895422098990991191165935021710714916851402635578473892491493791754949137702014889342180959555538605223135636262673049199765784392935407250336258465687341930879511029751427431612486265041989927365)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [21905774902142890748511584419682964,627197981398153503949095083075479592040980659241023594792887386846723739597680880385592332502223019940513,40891873363218994112033057020746402,212692057454238801643807279340403563171,4157782760771884409078683899997172575394846381904411421897356904198518415267764901,127616029919377285240288407590146153136,233962301555014423791446169010584722114,43243523518530599723453031593024195,1921986594551649649267268345641602916653766,1110983392621605205558531970055302758612051856531135264334107247233112998323489826279553639132002248661703,43243335332299306240429378744228568,7847281172309873762125133969685935980786289904262942038828,1742373338559485614281357549521543923276715,212692057473987812062000308673651186605,25963385922126507492925610730199983,42269215117469833962630544577698736,4660951425692828107193009601521562042878773440331067633968512276889662989346391988871104683964635245606706097,38182514099434170886295247772581582743193231898711245898481183319889355173981220994878742155268862741175494351794,38182514099434170886295244788642164284473378966417757017556142717152450389894916352094880796311880665975241153459,38182514099434170886266729269277150355277797859870913711755872557373483348794591188822495643898220580764903381941,4660951425692828107193009237241499261832728197305195692451532035905103239980562168811457041626930822978313142,4660955911744164777841549648303616905892079828809138963991945332980926410320136632070544777617720304755383223,38182550829008197860077978200712400994313460743269189678185360416462174840297107312242719807103891982937332227000,38182514097194426144117443562691932894327381988718165431717118409147693423941602084128891725735733595943177657273,38182514099434170886295247275258346333406589743328997751660343219433204376633503554414765262109365728642118818746,4620119213670417527534500218168896322466147638361049382202095303450487789147372040728737418070823026355768893329467612091,38182514110632894597184271312288518209378934233561881046036083987701852947866972066521653613369310179009243487164,38182514099434170886295247772885124757603502066042410415351569422435740143366286996557060637362946975795077290941,4660951428153585313268462862834302774031305464849066471760371993079825600826080047970149254437709582264540095,269415041646639487052476478322663701749358368716331969,16458891953818143569227199245614054489710500808,446097317110909466358946765,4660951425692828107193008994267066458602142374327215709961061638775594412634296971624740086641847699052272591,138898966006805054834153748072131269793924807116554701348695148946225045443261847268677503123776969680,1034939115767553344536490981507218830151171920981103492197085763150669058286295028635894127578,356903071761135192403415331643026676700,171958756330810543266862059472640756749034715871109107337507110728404961843285077789437514402514995674679297717633707900527549405,24989711411647997950219589423766496,40288013329350044785633,13069553010992042246355860416995210182237063697913593568229,1536051461497630959023089990543581764717515915094454517048323100892827490187081295189040536551,3142499627947608082674105688711598311682642942963068563736716578951375662323637224,2308629783948037376709519607059730924837866,4660951421590664813206121370688704674212487356374386428611178519655081798542178169150457312574328750477515756,568963797081644056053834127994760974771196237278513798650825084372904271398464677506716612552608419257326,8478221236367796998442934230989001393005580241685066280150008963098361684390449892492140341206007,573444107619501399921627030099331443620314927371647499020735086269851509478058574154018317603581533985785,449624593483999983119648042325655316611728232933404368353249997513146252172283,5457632250767101655373325008411402025705245895774254055425598112545441874294913787065514485778204731007801413341685062655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1741356438321616369208974041581240963205625828011853156588169630011790552207444515196237242529667441341489063717693278532333457764048745845732330267747270989155193002004492522607419293280013999521438320438377637883849650611965740495757340541430347741577820611270882278266207915717499030717129667269323227456059916085976452701368087388383735315029441847578476545399221730604872990378106012621131468613149638347050862077670991661566095953393778411794857475695354595959878786398332264557337216759354734570237444155979937545388558806669997186564291538902419415726819485830572658956823383387891419377977667308846235126546619994245765632903779846705442185385398797571286403384795073957597732499191207078403714561043351809335692347614522164727498650603122340849512447535871803572054995045836527635288121788244014891226247762123639344546172898217499274704037484700253393946907668126160377447500638124031221511370440592326081294373716751470648320704815662964451478479329976050813118282322846789705262291024354741715348986109289921020292649925675219001586183717526214086717884771229161192625183593907326790802935807569782123211481607492361297325316208841651506921428646898097135251874404436804485851663577782163939564234493782065131223778755838437074067627804564171194278773381805038698046008456666909134581296540916057146904106323958809452148831351946006631130303096420697861535452020966181684647177199025243710121038565410840808974781605054385234265399370783792195884286145786865288782081289525052007304908895001694976707241195384146441935944156242600065429935764379425728768825968685752938255958160247739866110993101370898350198388946675201199603362411284171434194433925739660468301349318175815317411023811549673045050504881895632457256499092077374063046581138618909032625908138541912698019500042342619833273951721131508539082475846455275486111283347498342894988681227740532809654034095579434586151585689899302972099339668183654370777281685212387311339585026393722845255879476948745825858319988398031240053057940084312047107256164667689878002881268518611940458654980041566922399146259194551102586932825590141068930421345407847128102388567595544963314502691456317411814643794038374026104098921571700223487819449267990389698523436072374157109957493658654971015238664688290337653066109398165134660655121358267736369548766030829211130501820723432042490136097114125685735308523708211744675095901066037660990204669920929728089130803145490362561508898522041769686011040098984514142218272957250144075718543738788582052201522396492663610526203259982380465864259527966089141482239217450180443264100258870288754875681529961647876039133197129278056416383508664987221205743222837627598691578503491876462431325901739157317998753317755130438339716403812141056440951525947093049121415876615658985084392862505426717595870818238811318513999928339040155770000689539504490356137402667225905652007187783415551442158370034223571134463084973217754603889847692287650302904946270003184026534188)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [612000591251862389527070701912088156922325771871553701431269231026391829636106227084266541663454418646663196152273920,273044542739339529702032439161288490450987305016579112658559121382908718497524870147513348,18824324472458768444223765541559303,4157609070208195841541929328994575030714027748456875413887169482275232832289283083,14185331999167518475440730566970383106992313247310379884355531155258644286415977136984955430214671,9345978221269749163822756455473297720216860851598102928058018656225202777358184326849879783611408,135618089919629541694127063806656017758892227126292364537204993692467100081835987395378992947545611281,252563623901301424001135972223662070802,40891804034950016671893775145671699,18824324433768419273541641257098266,138856393785606277432975183450688723746983169006620,281815159173334733749390673818695244830,42269215117471162128203851665415199,661257007027279577494405284965388200228171428285985924611888322131875574105603067612557499739114193872146353883290660,1536051461497630959023089990543581764717515915094454517048323263152104319400444686767050824751,32846388318598773143659907300220557621842510180903658803377798037625405298082335726640,4009568886547701799763172277835008448691870454112421694398465252926631256391195698,36997412994932088985068412476890164,289791500822561956476607513468725763125,1021393056021614102847511866323675642483178927534558111001185425454757648288311826604421029186356660771895,7405832654936429087749144756625890772590513678332526337082,3179183572912907672899575454786,26043871829302538359198280382487620,47371563053654512606277,18690921503427191568293053766568899750904210751932829296064017742931092690721128161539781466102855,13732465152881297704364014811889153839608921599601142275144,46278316022432174433936812351258794793327580305585327197380327296113355145998794696577489682206322220024455654376681771211851,1742373338559495534726633307168551562157133,304676168137035910117039183,203391599669690787708135267567518456913,63885019202875323391385304774786378297467765955954723804186369416892081343804694459451056357044727948218015521882,18418567331989838239479334831397981,384491543490232263274747378266069091586143460446468340939465306916517923298404,341258444614206373135644409565447175138872782875630694,127620654972331790884080276376581577833,38182550829008197860106496704381083799521218982906919566369292247357006848589182480016403938372959136880168901738,1372146123917421951762215368805030793583724,281815158995067740428888890052562918509,212692057454248473050220074585165700206,5713745070733833225420340059558544959740364927602598386810,5885477359126763641914963829383176470613858318627157875843,212692057483963877960795249494104513676,388068877769407265973050510,164843095365997562055793276340720114832,4277164151736871524389804977011372345532013951037381675156317002184246209356425533196192777595646712379216986718479686802,1045463088053798120530050204850726470720660,8564477174145105377782098593517922110373928086,1021393056021610027780548422226209041012649359088415141525908829583418904082132730351424295708336647675031,568963796580891700830825362632898519801329022994920218336325502887583227117637584086730094453250620234906,1350399954879906663980472133549767642619035,159524722504614782244198385374002420893,10705403158382752549523688623803283996257590431,8337787506284596308575813576713638351112974185445239921824,34401432907372293261343948778249378,304683694895105715256171683,116931371607515380943809617938805076602390108445861,1372146123917412048233636638166434500615348,366252195198899365212379692428498657118121849181796733797985999955293133313112186407700321104362430544821573663047020311612595381,76562253588652728629035213546607312927569542022048033976788454407763262230082111094017429924594425015,127620898371200130127768674774069058748,2308629783217791385889254972650641752857789,35340338645460951798318424106374945329050897436317519550606798579609148606,159522938108131595944444668578603244736,20991059122413396394878375640778297614635125337632545101812460987775543836650128091934716649224141646662430156964416607853761,1287211732179677796200997457330072331385400454232153282,303082807254493345260005144928639524035,234624319929393206961372946280272108742,1786179843303396051188526189910644763317552980249075297410283947875808121346104536,1128507268266659985069424038449889993889724211835477215,35421207493800379325674,41383583720077469602640299057813020620529679624638623205858547,202658907031052975367317136642472588716736766235237665690172137756009779731703,172477532835062244841273566764274415806097544977657,167498305478698542584103664857034169595,159159949759725352883831200107324674732350823525722638244380519043628221453869601892965633,2703769857682865580741826780419,44461260471892380535686792655772932,426754503997075399563648261,289508053954390746461562167060065122728363064097352447068499188866021180153113,2562385144524194652434503384940376627453915116917456531227544005529859719269706568946106725834434011793943346947477839160,356913295472288082165234465752157789497,30587775367369972208587614129757499,253903155390880393044806541060623801661,238297292897622551462995815789189653876785910152394310050822686229075477639603335813917554438653283617230783534141005689400696126,2562385145877010250957865836438831772664921139907460620761007310473862928749921581162037350614511230728845842856556993856,51022670073284440457300980022875214949710083133257025754514334335258631497,12550032055228729601473153355119230293666101595612210291943512033846433220622090939700845079534930,1045467075819014148895418194202507623570774,11539967888985150443199353509291004745417229053632404259706076267438691131678039454712801537854565640778617902918023622443619442483109226,20991059115024467975844599648655934912888429842797981419502147557622245297769023834674595168948848133328363327020404746329453,6344164439050416662160656020678641933090330710704866143711843000232353100073414470414924893523596060544178206307124709291919309629532032430034230640,51026462669634306120113310698068536734556537723143544806153657,20991059103942202592743451729431565332102472637787803903816040493300586315295290455529374674627407499486107696804847054593477,17363644242920512623127253035294151,273045271358748831569545505277615969993300391782249033330758844530583952499294261712821709,8478221236367796998442934230989001393005580241685066280150015609400599885799027774919019753217488,51971395084701013114682684318800983853120184189539999785120922402717945287906573767506051056814011895337739962377869385762490048563680542888698396646911]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7663462771977051712578277608924364244471907484957650520333212194192845092815885963910269459633320151627255034185401656849459934322145334949563535701012992126733463562702119845725394068606924883863919124784545479539021687599907167177709910257545310511043091469721415315082897027015617191424641018629889746435108126472184981301812682945821181379439859222306615080694222958589673511359572941053496162007696631447478477942752696282544684683997154655214241185931258619678093141885345471783958162072204993374196716736083217573761092247784122174646085427807316519667497578682827670416727141766282138929583244554077154401471435238207123859506167074401156909166761441437098865814802389987165244622504878636659290160465454482175743358846990837659303158747422209475891491890352626578065250169499959185627662404976607044083070001641653093371113808959032818097293736118089450117880926746517162358157388990329305966378621313428591052107353221668901877699918863635551714486025851077110710653570268548098817978240447222119469658766098356405361927712778406185250728865811131999921389558735024291114389966750945610486849511433715954177893983005640118714531077288924680581756227208434073867759473458366227834544151003777998822431211498689319284690627852615202498723567939462133266620737485808165147984248177349180498286935903939115432809595955414376675644220757091176790441055514328587108043839114813237081751257073642835912231378184144309524458235428711227370712632955615265279997146085499540556290978148827392952861900156691352007085336713818876933431279445958974572152173570156426082727405728797734163981718490780020688593419482484090442380779806541415236944077762620065029063307789197872323705726615245895784291632538301192562013284016559503055947579523466847823320511528886724284182272919816400887861530003634907692244052811696478374016237023219557765014235739235113357641707178487796548504716957016739189035471600889544875155636170636126478062280718416680318045631281369544804101173850498185838170888281927746794926192298175661277535807118949601532416058699489691674029467120090793044860745012241743549436528989324147269691874774898036802634690225443045622768555574796501315997464642637914575899338527201627661609526840142706744970229714841022922516759704193783516247512628930516664242338294490544519493740602764368383184651873849935787142904013756800950079925511321778229638583114313008772567763288794596084055136402591728677204792029400500613869644791757300162611729086707878204478827328184389682838274144677770180890280397969622461314281411898782318720360400543044619269267507621664031374207929081304591204751153998704845596198826600018970655464770959819285407025529408384964858160580332415616840758909090623850040359930109213555653094713630829477139121505850552736604351513172540316730041930139297743652154619920077853148054884405602677650549385604272694778301770011688777211610495908435930608317661617890456927474835382567577511837876850587555824407387744732084142021841418461716409003425668204635527346455996952537701801423718665963395644233404115430292427983300313610702503550152106557438436478685892093880512116021093382588516102482546767427403099588526101)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [16458891953818143569227199245740157480716050106,38182514079275647587098231687253365329711364461741693783216834150699046468185823064364605046591159149077964365807,16955440186377570170178449001196105522189879665633461086239356121183202958715230053708628670652400,4660951428153585313268462134333468189382903870050851412940782002177260956273759578540495602348602630311354354,28640664045419411847888678006300660,1660181766398385974209061983375135446767507588999067105909669327346079099571970037,5051706997079769238603552131080690993716641608337065549814,4526201378212145744371182018553,4440737483717516768912648466479656625249527051740976528683656151844775713560439623908201780928088493441720314,2703893177414832305747809312765,28640664053881006709114586780409854,2204299719875644942633306252039509478780888778751227621126185002573592079193121243402783465471]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 308048042093925294110901601384004987274171162396750072243008534310805996031652466974223829018853025030396020825607692786692492545178584968298008878041649376180753276947833051310244304487947373577271538243513882542548648058798236800255070875888797804508018975466025240011069783767094887433872911270914601050099552809815110543951512158611931755264538527361141120829398063898755811880069901246032777550111800851110952585290042867311655369775439427807901278484972798695938116876388486695956342286884148536142165718828903944724069351546559700418683630066719207863168679593789776880837401833043522913670234725571133653858113773525735266583702150539499003123206607705742315466778334874485870313347720178291594214185013067645653514945586773158542847332894344526822101225919399967911338162824282219443429590246781698713397663276742856438989410125654395762033463050380044208258013351824662515550892197210187635069632888430569681166303129234998201172205126196342224445085790446784794364727545180671878273191480220458185950821522646570728036868235369661376241902384516636353109592403210991122945542675717614490596665414607684937053242374448807194754004987581858054588800364890736656795526129022229868367119573544579984504065507157762541441707390546888947733180636734016280223664778191666206051403411797549620472357420804818523797988618849439215172207169565000039440989287217797534810093901703926447516502105793258904057256152744889103541659213773818569275103886083926362605337288663552499389528839227204980506314895268608082052338234763232657964447617452037614993106147041449842883435287350331739780755313610233413164884273488784087507398566773300489227941063578164380640543309152053632481975318347109328664336878584748759197849633767024254156431207042669000864005825803150454199438737930381694539289279621130068521757009849545715411359810922773498326605117925866872570744976431458184931321318940749435139954261101217131549590350141183539763255561096667459395201147481237541391075130484379205391553324273303190622416364809486131569130011954210391408492868090337775415654630892362349340452373504031220827824719651266503668698192733177499609174822961318469352899968699306033460282561905671912852854615444452268737055142225581080950813858501705567615464731060967470630007752740223390165924802670375624594179803170278310789774058624961703699685440903156728316915565616198728441639203525347646322003768396934524383262263648411714379402327078478225950277209631455870572692944924431521753106541181524047969972572441887244279716410358683519287795155542729443595420063689127256505000769723035102210857930526640472317055217384795082940789183561515179966629839446946178342361123257612115804606578326035158841181069440144647934084358610463348072591920754673203211990529056504885553293515253352178167099550817185851481218168259352)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2204299719875644942633306252039509478780888778751227621126184759184676835373076156035768033280,85141436319557327410792668401738562176347890294789,28559851264043388645290593989173311,552514816676287322310942818,3763488853013203693685460869219,212692057929624706413396537559506264164,16554934467505795840912484515798446648809457442055875432654613294541838775585636871771899065114725,28559851261625537006028333647437927,15219942570053648480137483026076494363833121064766338342436013086558616197536660324146321800929384,281815159173333524528423154010167713897,168167545183318105768902321348031324267,76562253588641785150036020883237254887815021880007763036241136089687956493857528310908674208428040300,87771913553154721262445094797215064421451517429622366078686605989788609949521619731711537753599615085,4068680745673937003456626812507902717482716400233663460704866057757155548725813358,2562385146778979052109176713962193537236552200001164174960108345739731138711116275246108026867500637752263031372357148784,273044542820864397641189205908878810850449025065999755269903870869084189773198949836431475,32846388303223007512672220921167575868061624616254732475450577565520776255886552768628,4009568886547701799763172253318072950190902409555350406530921262651060651301576821,1101598098692527218811876144030529353151034323624239222,5649208498832052543205177288967930365053916643822274734550059165768994267740226803558221957269228670265378346167546519671,904032306510794566375628012143119733152962260133748856,5738351814048855271098763283863948781510223906521364045945,14151900154776298546335021914016493703528536695972190624195051472751381529231847930518954316439674,542082212367860933705157283505817459136901862857534075715132254338930118224289064035404411898576744521851,15421794589870472916014358125734609812923763460791307816869202292057256812880605585532,5278679097571677947133996212349,5397709956205057776161970888830,9119519460974073188788728103956739593700496992268954620004055222440537409076473464688072170444435999617556607,63885019202875323758512154127333148083397262757946129306470447212363532264149579766360743771640513315537848213632,4277164151736871524389804977007295786963162929931634006868258114359709367409693002192117922313029429808327919186548465880,4660951425692828029777683568284733823249753970306863921353553739394294250484438418868848276005540872652431613,9220451053722023899125024601142716792749069172072160174335,35420883234627208651010,26936109643867417779956117622104325,10714344916156582185357067235988167039215089747721615816958220530452024898921253318479337744343306,247183734438624453837678099963078017565765554740340676601819747840282242567035330729910548,1165254444261573980250573286358040473248023,10714344916157917911027273317701596182657700389323365380383643523617674562745991200346406144549146,282480259840127418054408643319870988574,413439565947829497656572369723724159673170621077391281669663430015638470959395,273044542739339529039397390002726490257764074700267124799353330271188453024219230649229604,36541956938209240966662420811063165305217582473509,307071221468006483743758749000073158951,1069699889406013868998261842218,6179743455987057409354913892379384470655993339433135415596,6899632314545888906580225741704395716945293386777419958320950750564293696705677373251392001505856233222021424,28559851264043388645290593990746420,154206026144849753721635833526206341431,12971374537598099352688137584903616765240314767000404599103,1104544485145958006866262594358232913337459244010119500,4745496987223230417133649021266538436152844566852170083282773814124878,308697109349915024624274705113990988927094309265904635467598428207540887734392916897519771004389275048864983564290178069989269851,106066542606493086379902592935316510124457564058732461224698205,30587775312967424449863800934932831,4398239129353498760793403181571799838076045814419012475367862637420116835542020995090928694686774048705292032568186741088,817854737944556862636683273316752523316284630549855514385044775265,921570136133305751600813874710610552516452740425705903163069571426,2308608514839741603941840939925627305468259,2562385146779034096075960242034510333940777048606452966841210306148583797438517587184230732105865743437127770226290696549,289791501119667565757524818067067642215,134472424156832547294113414157609059441487527846250,212692057483891332671521334645304074603,28559851265248772635991076624146797,233962301535236399153582388585734087022,1220730338075357184707207787254482461614334261509506345122949657387411835301009053409926368909752663122287,233962301495612646489965377941788434800,159158857445721595962638333765108452487810548781874657296801055870230925624476278957646194,233962301535226727747097546726480322931,233962301564954213651331181950702231925,233962301564954213651403263748223279478,51022670073284440457300980022875214950374047767194557163144117985160208763,232139437557896114955821436,126335341702645645321108966688136340569864276422064792370196276417993229647333886299054466,40242836260739172444785331632644496,8544983082801350692624555005345955375134066963715297070783209571687425904420710646227376999080416,14632385263673678880457057186493217909681284705115706505907569465724400684241464631796,36228178038618187717149678149670309096230576669834661996491940300632015253986548142988157191540057500235688616447]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16065012570268841109333347150858904848234389496165173571767659161572745222129175986833220542067816504861118528576791564380913235199912527446408515674366542447340363079421487931244575461823528028128683633553134273130638733620764247544680623026300329603823409517821211061872516427828368578233000850161445539908623034457259838763871466334594376239545527535191033252535380311227569592800388418735642058972495693292788221824109602807201280745864825792353453851645072434598357093274274517840209757681148532786556949523753459982796238107636075270992779422836075711889256221407244928993684929131371083990660853884667031796988412839281184553630349329621233928515484610834983766096746291291512929136352087734217729957693619239521198043163118905681346861451444741471965743434371065495999397400048231385763873813850565852309057345712129440949785127407918275462391053312502980690479005965138134767030802997790617931485888092117659606153032635917761070989588116465881947443971701320515166722517257484510418387058912491144939598976670986974738095707896103681418278957072010339706642414537006756338886895810301212837424799030614982564767817930927919905369485259011866509389823207012066230567775361108820733947925037162307075159510264971604856167824041685361675829819369640464805841192965298099753944490929711845312095801959312516736815642656413611263962525924373568845658491801319729438168441280714090622625093893195491332041633401923634365146300422927511307885250738478568340496234918948551949156427025025699484370466261697985908186446746045087164226028337791765703518157800804073470576061005218127276732829119366322612851780836539385399593209543155896779891928898745490656412724101777693632967659404695559498418302070410607868836374454274642273344265535610401263549146637407523116236990637955100800665192067637956339815097356852659581471446692981824693711192667462000235136795179356215677102145644163746879939345678209497388592091247201858509145636526604268702612181748231899468010649170696788050829517204094906238580989130305480022125069656867591712410499268382078878057186362770798461156396739618005866715411858055256537223740605220581881929291150185428600948587911427388920633483118018655941507896718411285682736869697632195021381242201328541192495972497143882271547086901478676460315720269760669788187888489913151168480934658015573127161784497018750184838930159393352320450325207108510505620117004421245073732788661903202708773961487833703280933454461241085305027279833291702094939407339392047059307633785642479236125513237702284838635456207848214970261392768676291484264605291718143861601294229912615563816258844800966405014361729405642898817926613514234967442676302220895399067583053984901745671994554127573244541613204802579286213466495083744779676411817452737460791663892468184282158190009857479154455291156009062041253695660428604367233647363116238157090961596329349521951795999848196888977958119803980458637169458721318439840196108280632902864870945943584049794942304856900692473135924166311098067560216568707203132519099666933452140996182689223198857587470390660072217017236789288358383342708300267311842141321002728149745652636990012606925629746548971286911078193727478077183296000203597982251895161)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [212692057473987812357238285845551162119,1742373338559495534726633307186147238093576,69453588510942876236171784639486791355295996026382616683184315051125768314089932152462297719732544278,546329209269126762632302446688593689638892361587204096438724305690,7185372117009398029274453119819309335642628121213823821926423788102428,9345978221269749163822756455473297720216860851598468303467351381954753692520701281863519889892126,107065778460608850265677198616495065101089477778196250826482464,289791906777763158809924318839562707758,568963797515528646929448443534731048488905898722501739858018181747609218227171252293696028543003878597615,28559851264043978941089957041185778,233962301555043439782094423179441775604,204715715834702797046487874998929105910,3763492480381030438511077401593,212692057483930019773542571871187149819,290370052970161854091564477485846026588871671232439293,40891804034950016725963358684750846,19179936792280429835188867354952693072593855487]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 266329460069992101380011143190174423711112404226672901319770948111669928148119999398064310069896433511230675649176528483789453694044371331023864146998577574888430694008357488612830741351972916007823659526751847540742907322162923200211086845292053961189304375244043419311492227653183165842670238194234645799611281307970127997839289186692280448024829842602521331325488933477068087008333634101580774698632376543899421611073639752062938992302064011474883850545636766226467828442568798707517793066852344759695033394414870038029378309306275342046566924763622073931704196235319147558865196078535933418292920341265537547517321635424471493907903807395329813012838964431293927053254040584390439107980904954153811750816375293936500578776626709593929436677060929757387824155878325694432213904921225668914128932791096722087589505666958082574088510232373024340984600579718558449437280827993551436724226387074316701957553922184835795661553138958618182070625101600185984537075653835860460591186027512771493537068657345554119446403586278174130641123853619843554254999329038128734598142151263380793556620457182107823900980586114942695372832117483915498092162317162864391204339139724551205380567549191745040821244724660282580986098764779224600494997120490472438547501680907476307296572839056221450792815019473845749205469316853806149224218633082618778908882329700367625529806109878394909296094809256384631261843527326800806231590300744764096769981690967590755006961499731702289368799818383370609953253967080170102747216774753275090285857007516331419076212949869253322700647072943770723142904363761949403188883049797254571647658836431959674722216858532217204971740712274760238840019799186007461487859710945821982892077563636316511413695405894367966371233972140638939760190139545475184995517976969016237090047426511175812588553575322112085186902897884474615951132357832084372876838704065034322739481477416282981975081885318518726752352522320431335139427069116344992622073307017828943929580963441258527365512937803808507799921508638384478014669838047885203506056082410699139886050845299983412095740059082910102858102229991337568241788283765288629436408850848915109600375447904542775468124163412714356692581642395242031618296942933125859932160534738404992342250360877843549264374531226680912124910217229622123744348875371296138551621631106019707745958099909578242822806895793386927092885679078206770826251777315290888379915471465802480276427103333017397150911466242120239174831904533688034126990063580949426327503388116859254679501871520837290016411605120439545422730411834418696896528278743214076009458360824262535174606921737288022551546130504013092684288717494897765565086819064726256450115491164242019972155829175051879261808254767313184791409201292196156744866988694829395252081189235768568596373438812091646721415497770510391570101612950586068)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2341300876746955265890076960502016124560384,212692057474026499459331585067008926754,85175122133508940499292995526119079468504206339053162094404646,40891804034950016707948960175268903,212692057929625917110103585463821411495,281811183622982011441178835392545432747,233962301564954213651349196348943279277,233962301555033768375591555938642797744,40891804031323239267119471429133489,180786691055414826935007816193742939316,22068687892321207279888501615797431,904032306555553959090758237076506007704358698726204601,1034939616672963490552302299273405281523190486423138174648718300446809983615511469183119500474,993848155982842753663655574120842122105737084078761148,180786690887019920381739585985157637309,43242859928264339102089824987948222,204715715834672573900997509266607875263,40242766921589124326005875112584385,289791501119667565757524826864502842563,24487568622627189143082147351732081937617265861,2674044787859239593324167931078,536890516939992130574838472980232479935558333343441054195338000484667510221539162442331233533484776262966213060175047,1140866482088592427224457575131017787572965348285295243839632508248211057343226975385951511754,233962301564954213651331188545892689099,233962301555014424824607952324516160717,12283359695003922373087546697964693971963417495319501858239339522914002727891500965379683473532117,34401432941222511394496344577287383,135618023157807479711065562713625454209248461567546353255096740166179979268760949880341356054076040408,307070978079099702552187046210858067167,8478221260740521327931275267807820909642775924152353111521556079616533806633718876589932392064224,208410738986829975665800564248829711458490041833816337340921840218842744571484501536771753514458816694755561226495739160983279310980255950050,74556796699004270321168920005607271716500168368631309036965207369393690323023593099959783925412869069662861763811,212692057483930019773488528675658573028,212692057335377215059278935479899137254,25963385905197413947661485484057831,233962301555014424824607958922659931368,3644777174116057581337192178921,38182550829008197860077977703389164584526818587886941531364520316006024042949389871778742913944394970403956696298,2482854357028789677329333220856673905943788,21696115886713367581569410883856090192613504910596813965337841,877076629774086410166747934271788569830662515753605264844727100658,2009122805207763683062515743160093160613109,2009122807885328992732187135475976660690168,281811183622982011441178769421579330809,4660951425692828078671024062929392744348815070731921053287037187326720565050350462721564967277525258947634426,8478221258750438935895274908581007773426162600435174483686931001137658955264897561210370511709435,2009122807885527038957004798872593566377215,69453588600582904925656069904761520787353057606679817148592234996429238063139648023267856651141620992,69453588498719169683465491771885661241339383290879919848202646394938186597908407905461240707443434753,3644649025912854795834472441091,1113222590450936668553311536125720339104977278365476224158810414668630470180545212400269186724742943581444,50468697015115905426592001377368972933851538885958159921633538741623104774,20528264792885067731824038988260617,16415090839457098117784575761783034788082787594,3479275619725248328994404160306048305324991756,66690577303360200516638482261790904947753847081882024176362766,3683324671367175189222069034997408493557809644370094383217585447595892848311444751,112496354532402129203304231190930091179697918961329848215577873,4991683760158784831758849025298,1287211731689061386546633809990270787535718814485587219,38182514079275647453599041942196485174594422103179958312262687296351645197874007181569847857527254763615650161941,1747785950090246299017133100364993969366296,117290546968631103260647884819991598511076786939169,42269779647145509667787327188378914,70273907754918977420519455142774771105798123663029268852796635950256320501378281745771086661912995107,2515580616927134278005666283063543763248424,269079616357297985326915219481296021616551798985250573611115043950524636344544835314165035,4068761257913326755255877899085367328521184402573889134795802622839524199286482222,76360514105272210953615805104524132212032098530284399723794902392894521404911746888397829102616342532263711450415,233962301564917944105729211209777718576,30506011848043778158188784126797105,5890273409659752066142241552359770374144247001434328201363985923577716990978282452304382950834679101194872140,14318020414761881520883466993160288848207521252,48253119771932689793712362855653174253385621457615324978667238073953630812456275427956716129259418170119612900837,26527433132855353668569709187269343725173213963216904163063839706337754205313834624557468749340529362946666878365131138508286,47374697811897064662527]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 503080678411322131916324658704825804430110606686138075183644396047026047814126074098401593266735267593045708317795707350747639621365133151121675483412875615190678980284174422871533127845210951842575038570598474826757562199816662473005487114839015194638066619662724942351129206334393692364012741084198583227586519219890754482497730889755344634905908312995704721061587439588159411333283153384338003500786454878180873447797392395683626809483101063108782345150392822685708526281539952680541404920593692547504656617025446762857762118457862729720493820540207962094904400427326164824187588568031640381297269355888669258574649046315295315455105937627799793670665154363610821886339445058401656012242082620046108783137640456498742783945400842145396927845341461636655251457440913920684531648777913066183935307579219754338439934686338440560042852721737455838926192000876132429292018243351357027237275836980020655648099340568826281004613521906652478785647928299524530535210298946713803967615690248741518663437715878930773923003917766007370539310904420259054654019403642559733342177448409556875889853875056533585035136661613035095009446827381665252413511397321122995090530947930502510883613896577336378874321990058415627551200208417791709383446828128031834456143156510896289345153452639515342630480295413831871605549448080911396078644928978291620603854369069032854371830154523611262726794870387498159669010846128608705040270947641171465595053886814266550666617251909014862334551983859194513715887188713891942809416934597067804456081917196405125930630642948529328451335586297072169519169636413345256704929665544157331959155557376519388717697791292270065207030433222435890838143401971738114890383807650052578534212638500615102282722247131954087982930699081537410637975842948607382935964395817498440343418246570280172871573068340960715423929645661786979203669296735530648811162420118929296983422242427889847713402505183770682003574870788542585546615803420226422747167920613384440082019756557859928001149957999729986260460472164669891208750864119577616728434908923767316572829619817184334838463693427653520629850209539120059934133729775388420465188730974624841657325124791001249484532994518466416983259003791504030152362012348651951316032680292804539730110295122230135866477560243216760675612016630829207477399116583450884380176757816145075527163184220221499718648154546167298648836217997285384446681017355279924871288816985412870089221888450155310189153150878337211796956224504415414029884721079697094945005212145246712185043319927698417818490249423571036289082179672362338049909389117800820973462964079774922835180162706445848676874092552520697814754807641337326281133620036640012653101474767105963218087120146290324828461014685215370454621852489210828562533068949202684798149262111562229767855372271822978071011672768906106779273852449492833333675561854328791134188948937412228766372813908761380102712072298804949219987202754974541853311813162182098110215615166935693505095118198168575759151272131117771412581005864143549144293458361549059520875101732424557631039887109823721662741501880727875580821356684645749013845204890907486389050130501009128819156)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [253903155390880393487528398829653042746,10714344916158707357424127108347361385508774581150706266901328940600321298550624933603305047828031,180784175838539060289296848475253909065,3742610222381654597143850918744390752745345130005374971104561487922705800050026064,40891804032532165068693313546397286,10714344916158707357424127108347361385508774581150705910089405764110351033979132571229520952141462,10714344916158707357424127108347361385508774581150705285657638541683213806618187000078931528361901,10714344916158707357424127108347361385508774581150705285657638541358437761431588914198596489947095,395289557171661395245093609202073392900880665909544159907799686598595600463041356953957282553648812489798596046202848,2379062483938505986404325306613076094034451228373476545127733192650705579070826465,335788092608996458709399941532597681787768085209201377533224981959127232820156158969659010739130314492025351388949233202265958399]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 515355588423862980763483317466697571695349383255119346115675088536057063921135651693518869885758145104132254668733185494764839978603376536481692900419669063156663790501370928027083717804042488401431295418868612108337260218359111856272947084256975383272358334915033772843293583286923678254474469140498464766229965210475090493036123274641257089907841507166110292352176676083728058756135352575851662282049531597994033415527461234081017664122755468230575166998007074986156576112720064920237226912172745596338936910878444109117924606481632832766198519114980832936643850169034653607431885829471792136863238632041999439504532534274767389011404216189037313980284410043699582587195538276779183139130101803600576079878250232290483760993683453228941992582922235233653858610432831711679162940284847118846113954704410390508113921705018913153592130535937582978190154382935907961202552766479721085226254954683464815299392583937112553814174475110198581121258914954424889911773875200685163461727332123216293528059314634102083139597754237108195458554710039089407025004828158270502192679792068634287545242172937783321717127590420000910894735841315958744475277893814433184466698437848838160678375310852686025438402766011674329287407320252525226663528618124635663865045649297111757570739928397248440605745135777212669893145934882468607660721023067333479975682484636789657622724420130634923632964057087449589877567978208073925439943091235324798376608785745804422967214245950095394124884780244798470848954959418501199101061086678106171473202646283780045739386677125854847591549354074874874167161197604260667481443948235319513040142698461219260534183168317162925508658092934884356372997258114799387846162352515602377127512826067601503158524317681137411497776784771054689534666699379414362111603660078241922239094079225590742188687212196032524125845052795767011667142628886257572828037731937614760065587768509990503861959471672015659047685965388823346155455792110181946332922702607698643588094156443906095727523447955384210530997786285003333054305036179648166122102419920674056068287567643027737932741213518378815657208829742461094626076129181002583967785264606794363633178316799903801134552013287035095954947934252988210840012608323624908792343787671177147371860556230213732721736213115027111738060043990478131333092001029193108269318033243045988799393150683518129807861394147204731368539744501049710054736200315091068661983241822334498773060521858902081602232741942215688845692878692172211415330316587204731910544038258955177533416494766576198126233054975437324298363836128990591894956101277363916510284745949524346728991741656405040663010957792140751587464420099976191390034646469531566171650988820291163530949941672025637850483261930637755429219609599662436660884227932348857917450772231501877856298551252985)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [180786691055414826787433848210903541769,1307903432148279706716812391155683762879489084613123203815629704755667462385830921578100140232,149014933847089500086329075592588191115030234239322285418499273279647623694262556094464129914036660425,29856905399157844589162622336018634,402582038136814802204469453,281811183622982011441178789212788631763,28559851256788653135949100611315942,8478221252283294171450979145403232588497131517997034954943321771584818903891683029374704755517672,69453588584276172659223143992534324124301918610041336261770649765100904294479325427975551761497827561,826535263452120696571932365900081665328798908040362888049743807177361834358008485541722453137160444946666,568963797081644042126658521708353142060806641886362143810470083110608027652980303276620997179534955620624,184143587934314303971104787869780944676909683871578265415103609421998501515199850731184386964141160904545797732289530166482413867,1034939117892725411596363340701560704584711205618736392007977125324923239663599375860325525964,38182514079275646919488197507766918674531352660684784878377426969811815532833436386957315066954537643726891755983,29856974723799454148540271345183184,38182514079275646919488197507766918674531463142549515058623273744638984932886882391062994150843709979334084241873,4660951425692827993101586609834828939762141496893251349929598845781126090439968712357541723823468414926694866,5070913132336810586925625682387,69453588584278659943353259147157090962617506801809663433123863427640995166229310207001723393936566740,69453588584278659943197624628339469164107683184826462700851987427861067044674307073208962467665914325,69453588584285622468507361641329644515581738676587869086963150295905233540350811306167137934923377110,1034939118864059857709227876161291657996470659306385667537965979669879988021288385348441844183,4660951425692827993101586609834828939762128010335890872769553605809278396450575424816318364356872858402662872,38182514079275646919488197507766918674531463142549515058623273744638984921994523579603501030333463023866800613849,568963797081644042126658521708353142060806641886362143810470083110608028302017410593474450745846996773338,4660951425692827993101586609834828939762128010337497810813812596084820358542267550311522975991297593795783131,38182514079275646919488197507766918674531463142549519477751992186314227619602491696162479426599662824130244356572,79967838809709166571174136946093181937027001553240811049753522559101455848623140591222368452780023881012867082717,9853439018090428857922213224739473850804104000108822069720492124089222382711490185595086936149558140363450846,9706655106667064281179120687440140286593123840802052077801286438368459318641827157878605748750510096423954911,9633263150955381992807574418790473504487633761148667081841683595508077786606995644020365155050986074454206944,9780047062378746569550666956089807068698613920455437073760889281228840850676658671736846342450034118393702881,1191613656427102782892795457632738082662627124089610705363740438493040121328512940109439111467896343210466,312791155337426099564447313983626597781760841217212582667283859393400609517553399989937688893392025893500978890648035,620619780107341602273885271329800155784600681214400474884992279035448211500907953831484459636160491108635927478643172,568963797081644042126658521708353142060806641886901588234107982920510297267938735645351134715388373346789,3712417660000605516177365798683628656867726628855336580279039290368185192257196229301430114939003181991048356561416202726,312791155337426099564447313983626597781760840996033171980448036363260545731148432283487596635877323228862864951454183,4660951425692827993101586609834828939762141496893251349929598845781126089110010549826894390784399253600053736,655096535529137492551058529862395346428125196724148724120987148272243627491015588156226378088588697227341211348609513,2743953286622677802608978567567183743073190508359346768485061044380427520041418097806851308582906647899974241655801883114,4660951425692827993101586609834828939762141496893653672924944538958264946711440805788369670438322638145300971,4660951425692827993101586609834828939762141496893251889374022483680935988721575164881503670617008186081782252,55317535860915013011246148602192300497691837519899085485893492151654774278321848024259980519048873418752365013485,4660951425692827993101586609834828939762128010335890872769553605809278396449845258070586904221610757356366318,38182514079275646919488197507766918674531352660681491057072110375042047740745687937517958933847041444346129918447,4660951425692827993101586609834828939762141496893251349929598845781126085787427367911699101153876797793872368,249128033890270902242473870310634468976194712441493016209833307466683519519684907357411096129533540121819772446815831353840478705,38182514079275646919488197507766918674531352660684784878377426969811815532834766263990207299680895017099213253106,38182514079275646919488197507766918674531463142549515058623273744638984883878245943034703399344420659656000645619,4660951425692827993101586609834828939762128010335890872769553605809278396450575424816317626451081113001634292,4660951425692827993101586609834828939762128013628908659967289427963644211521597859357793512199288898141137397,4660951425692827993101586609834828939762128010337497810813812596084820355883730429103277361407779429630978550,824295518709942892361374923619513221050677262543128214564485647009795848099694665691758651953962002000375,568963797081644042126658521708353142060806641886901588234107982920510296456592823016642620223094383553016,1110982845708791469352124192763063105339973994271068228590294239343971995903712024835722050191519257831929,69453588510942876236164370325726701911719560777209666532483884633851354627158137062426726004525476346,4660951425692827993101586609834828939762128010337498154098807003150856388285331560488142883849394843172317691,4660951425692827993101586609834828939762128010337497810813812596084820349902042139267053004099336305595492860,69453588510942876236164370325726701911719560777143816383114023817212812851156445394388541489664862717,4660951425692827993101586609834828939762128010333078682095370920842084629644216437288290903491600153971894782,4660951425692827993101586609834828939762128010335890872769553605809278393126612959804194292720781753881569791]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4644997735733458025262541475285571109640029097642679066320151992928051749562262931455460062978857224420200209451588336659119434936886818812749522252067488352305949254426072002658641147004340502953569299762955464959204973460144073094334653674671808756216457281976594602197719354649720749160243278191189195617670324614809273999603451435195566954954193419568766513669879154725507395702722420177497267725479213837197886566752665824388596981367713404873131669836884302176093991900119064452417110120082239063298599212267374874249001192040526991574593046446268312015212937419177340937528102456676694684864960800331741652078670287472433443022263636546628037739759398889089558621833388855660835210150439711627091711492528746543250890289654155377884721038945311671718329814553578405116240260331812702238697749216471545953269953767181204890646328635469253923758864624984291309566718347315454980244890387166231573259413518852605750893830494011403199338335005616747387435024220171671153265043272326779996614751843773114904742826318534164402115013853629393641716427335007332662906597842396596378709467176468601740797842681813924878279260479321002120909713223423858422044348257073219129047008124500891384621931837591733180678981306688834917249457011853861563466080152614600877431933480911259468425418118472136603407113964579339927444988782769507344231769447520567094250076981807757774984854700016725044585620240236285024113198564961452730480986067458584374087160436252213662412916421658871753743189068422911833008112736606955784993519745568128286037673216254084355303452922029663653157594192489799277838938503790444035230270795644750695834917233244033868547931375246830505071376513736607236084187561571189803313568300934829019942737745747346999457878915522560773716601903450049783052026106736153855136969919937375645308888325918420699826218125593786924218409514333163124262987374235946950792556783403749660581555029318653020004870660458445786615849175187305180222562022650201153364300540202525302234632647655050766711528551407997702219936235337938030468741737791145210349797460029321387199652398054496763040393643314066538224819591464666328596872799085457011178079895627400176026810623469800720923142134987284205447717326475135563720373577986505342261710890721918595080205210875261302260015485177631383717214587942167672491325303223447618513549027999529918358056247320536444183229456294329680643116282999188737790414351658166054862631645990763242516465941532069519174542802557438690836307359406811428068557680159507106636953174111645797484511832675675858389112780283853156266616541008621130660105684466016487199899647217101395171858623015801083159085318881233679485175980486921503703714103553641978945153157914372746087440331523282497536457622051162329978003274408893107535436044943757413566634265442539297964012363475427341399161961767362796050259075447528391255945840948434485825229859276130794039876318256774045652934631974917750406167861183604566903516137969922161086962315666678613093199351600238663153672835683350322334867673486301524628005275729281908872572388248189)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [568963797081644042126658521708353142060806642288685139156163260249468286809061088852924229246684416289280,2562385144524194607631952396153869089028184809439503744863831720105780597363348671401387912809307769955328952758601624065,5648984399470780252180428871552169835080721147332501766318636053214478899078869824906490890158869757019754777551464147459,2562385144524194607631952396153869089028184809439503744857248295658533593108561206992192538130853883003271395636093757957,2562385144524194607631952396153869089028184809439503744863830313887830389898594098479127945906186934120116601074657372678,55317535860915013011246148602192300497691837519899087093052230735038102363988181348683911282309788379871302494727,5376637732640971325656614910898379443073302024817465488862854728587055353744915253996820571628453694088716476589698820616,69453588510942876236164370325726701911719560826255518189247147230259390380834346148882547519478934025,9101175952356189843933504120124642157484831201311302286946568407530266494630716826357638698506284958484638218,4660951425692827993101586609834828939762141496893251349929598845781126085787427338195092348615056336930056716,55317535860915013011246148602192300497691837519899085485893492151654774278321848754446539336947264459115082131981,4660951425692827993101586609834828939762141496893251595134878637430275183918621433468482726998105316210616846,38182514079275646919488197507766918674531352660648580563725278576595867653237001171625058564744306665439509981711,2562385144524194607631952396153869089028184809439503744868768233777744215489724348741688479650695888492555047881091951120,568963797081644042126658521708353142060806641886362143810470083110610686108971873108366804793655516310033,4660951425692827993101586609834828939762141496893251349929598845781126088445477681572851061014191512465025554,136964037370091653161587251219626873657383513089265450522283642971804776633842937673962392084307678561374069022291553618752679142327440222739,4660951425692827993101586609834828939762141496893251349929598845781126084457793694218102704396978586222963220,38182514079275647620497478032296216193019456333472230570296802145034912344002493660713474723679611787782098364949,568963797081644042126658521708353142060806641886705428804877149146640428686204219239896666924425460951575,91052789640346648558577202612258016518117635515126396354746030840423170461274906728014663352271874585,536890516940003329298549362001285267146961175564831662422824173732342010167043981401687134338211680650432571095755290,2562385144524194607631952396153869089028184809441160285326570525804324810807882543020183308030882569489733417646948461083,38182514079275646919488197507766918686291928489539089915582172960550207016205861898408863603053967186989129247266,149014933847089500086388364761332787147223475806358387788509828810692985024889494240907889696657484326,76562253588641785150036020883237254924016524096294654899900109354556936838630541860408482137485978166,4660951425692827993101586609834828939762128013628908659967289427963644215510255402373517148996851292444928738,233962301564954213651421260540050713316,233962301555014425119827921705714100966,568963797081644042126658521708353142060806641886705428804877149146640428848542730278171890139205701053159,568963797081644042126658521708353142060806641886362143810470083110607363525789957913077174271199710128872,4660951425692827993101586609834828939762141496893653672924944538958264946711359676149955063756626849140157162,69453588510942876236164370325726701911719560777143816383114023817212650591879616181025149911654574828,4227335508718557232882576425868856015191150518263980620334564812763853062201016271617273126577031871699612728744859416091297414566509186611028167805637908090623796124429129,38182514079275646919488197507766918686291928489539087103391504766368510969030599580795890185797564557359059151691,4660951425692827993101586609834828941197745176945689343675720796675843622154995391786467999385797188651166540,38182514079275646919488197507766918686291928489539087103391504766368510969030599580795890185797564561758179404621,4660951425692827993101586609834828941197745176945689343675720065880423468300722764758590594763206889977260878,19536142111303805924968268662615964400913023515172259747879867561929531383215546787257140398693315069556242054337022197115656655001987919,24957425206976408805042435104173157448733434470712854543837065098351591052065168773928796782093470032961948269944418051664720,4660951425692827993101586609834828941197745176945689686960714472723441169649431477790792928559178637539126097,312791155337426099564447313983626597878103478296786102485478055989421648524328512853120722760201999327121434757671762,4660951425692827993101586609834828941087398121819864061787382582272107631373241966454940763609212696230210387,38182514079275646919488197507766918683578051398039488773151559805227566665351595705541545377119118071840213412693,4660951425692827993101586609834828941197745176945689686960714472723413929115094082671050646380260142826498902,4660951425692827993101586609834828941197745176945689686990646757854230488929359101696576582903642418969684823,38182514079275646919488197507766918686291928489539087103391504766368510969030599580795890185797564557358790716248,568963797081644042126658521708353142236052878045128135615321590908619864393932383138555987106963470265177,4660951425692827993101586609834828941197745176945689343675720065880423468300722764764635519009185216814230362,38182514079275646919488197507766918686291928489539087103391504766368510969030599580746370166374510121503865023323,38182514079275646919488197507766918674531352660671618029728183140616797908034800150495181320603662039135358659420,4660951425692827993101586609834828941197745176945689343675720065880423467636108766866132658311303359837088605,20991059103942202225720954029292495583784334902945970188949771808805293732524201186086558788142046515912629383824224714599262,1034939117892725424263221285865374911649641403586585355194982525617390487530022281011817196388,6073753298938791006787580389281634572371364897959494777800945716779573482917667221895696360624071008921430885,568963797081644042126658521708353142236062751876039194627238607918526278949305620521220298418165521689447,4660951425692827993101586609834828939762128010335890872769553605809278397779803420601233499354888173281979242,312791155337426099564447313983626597878103478296786102485478055989421648524328508201066175961558166426990445380873071,817865786845171463988369760314518305563081331404667032554831391623,69446368038885401280230627496357591597473718656711839824513958085073317272128869915834136346090834465052279548916,670513571998710102039916191917481210613860794812705781,29089025011916815364135231419578815170506092547899696051125816190072690141553141578847357719237382455553769981924265441733622,16588309264941210084010436800313629700666212017631866848868006881963469031798438607514810793962490,4660951425692827993101586609834828939762128010335890872769553605809278391797384964019278419816974693601225723,1113222590450879635523284977812842532928369531887363369745126974900696960045843167900280762919361812999166,124681769533896397339331604389163113061465028434861154511665679080188385619035049684940744596742319103]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 818118961441769534737339964989239566870655676568527913109681298043332254461831119800324417850014659701399359104919121716350640598088194191184299677221226623650447597784866232462051572166319182031221498546696588362041418728017253325355832622714121275304052229350757077011328574397067979146512662388776507240103834066153772765263652052696065563016266919877981928413028283122160956220916969899404053397468696671761239208419558260242331819999040432495600014660141080905877469895200827358954370691319197084146860179717410366489760330296885029468659180402381327230164001013252263803063810990759546061536620901305911317082545682831317161940089684630097327832612484146074803095105097665520816029981941332211722950319285928667363218539104749505723670865024408424069678754880506223672054624292558234926177937668040821776972254599646488520619237430611536551538611150422054048036463684395218239608666708624000879712814716373980563559417096628940486132201161704078340915080217584640658305282747229155915880491819943342418493772755823999955606496444240317174851288556866714232248872516629256201186653722924543411186564250240075761300183643474851641952982351214744419279170566589948074257972375011514442545622468741353262892394608287465961113690349574208215366146420453777107734052770523337751848589898234701584210405973559963891135675929073141504203946891309125033254098024501629479524337125229039379025720936525527823923639787506758203046902855342588049874997994214121884125024516235012594904704586806227465566713265921944486327229507455803748322242686897239121841296244795137543553893905971792865030994945104736670859893249202626971523987780235346681789427574444236768067434157366492465593442529815430962174609140764399921185396569005693089750534791200944397122355177720409182794958408413201343803380304545062642787948464223742091135356005150026248961904520697847727348115852198949670599209118945628594629084384738489162584238349447120249788887099366986527084315489995242084112005561950393956602379210257488891766018122578263545261905885424077037697697750466927200701859020795133303675707334592515655003067922294883786351410915248010121810126255051118886172323718614884001468575864541577192206284086112672902478090399619343710825644364716359338459266990278006260837069811607025921675954562414973049605730635714300769159082582603112760525977640134074577625181633638440513525433936375657377692381362995472808725680967728025882448195347073923805774095295184659187853868521764558270951957201499687357984764894285023465587421239921569106115415308608827769820890101986383862977199287637575056349400708811614334711354354559890336983972900159581389340732198809512483764512738176974342143947026488058579905025453726914950206600093583695780010074803835975648954405463731669444753292728545270336422269083477589667694767626057914306566938796679839869467843056293200014542721510728551273944637144038370176922756965879331668616336140007629485398891853561029821417948751952352195478506161210798313552891502754790125403596308070455524283014579997463274921400685545501352040250758455786782523559414773743243219968414072148559229397167920247612819530613803272514182353730116513046911500733070272183168702)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28559851261624356414425208422181891,2040856853629099231170345945584717569853040048748125932713261068840225167235323418082963069107394372371229131869643260479659097304150,30411136949495959746395736121903621701196432840051143358845428658532874493337781099641760079374981391194267935260021438393431,308697109349915024173354529221414808931682038247223007023104731655878735795420572695704621829031349969318726091755975163101949019,573444107586085859280191339448080926154994008177425511977089027458105694031660480904079926332192049966174,69453588600568978478743322354090882056958266717600411725767404785790347480337131807704572509024267361,568963797081644042127204934404045324450749692332526701081604481797536948273083481256403481904130807671907,160190797707605215301508561628316052582,253903155390880391863980711172357205095,1355839157461756461320380854022915872795758,233962301555014424234258105368425573488,8478221264719350075082127875243614753069829306451859066732105570283569514928495254034549701717105,14185323849531036181217417391400281761836538441134814983646556617907186924822761797672455379201167,140913746276146785668688285771135495312,38182514110635902467477313016208920106666507007533498147933925089231522835157832456974809747376514702301387140241,38182514110635902333957751418386824432186399375763473512274570599836337972328950403369846464343854861722421669010,38483182627596004389643719329523409315796677748811940905355153849988156687307968851944902836362363648884441459859,38182514110635355521276555665405798017347252729041251924012256886096213185659797208569532803773238995925113875604,4660951429520783902469231726911458368869170331495366940250252024069739726552359035341540268050843347397487765,4697654129345215379595180582217213050913373871682321847777821778533365192264398629746063925259975189696982166,38182514110635082114935957788915184743851230267751466073737985645172678308351546670995146698372646044281038023831,69453588510942876236179195333197898707025183669002561895521416070354334745326844962289011984580062360,3644641772358009209633389456538,2308641082385991632884276460399688366173341,15991860620633974011198150178342001797882028834067944782276510371584765840948381475334033140011655989423199936192653193237000828454284452,171958756361071284025674664797594901129294791509921045230480309295170842392351512125838387224975469873831101284384032836487851288,29856964829951874696118778789932314,1034939117892725418835467102866178251169751481304339674572951994415489048180448030640889245015,38182514079275646919488197507766918686291928489539087103391504766368510969030599580766179625887751124282840821081,233962301564917944548577176365174402395,568963797548944186579151872228597670276111959514611489738449651953215137415023478372743845207625749867871,433460250674418546981988929299087518774551663327807561367173679487685321154118484712882090091674253436248273065192804,4660951429520917401658976783858319679984261714152010451340809064223797502773896573877491526537607341297216869,16772077008469367557939073700137227938171497831,568963797081644052571599975624071590039903477427201468494277495864945623763990873003655944109472648113540,8478221253777206571797408487027185294770340997123934544989051155180227294945197505389398006541718,568963797081644042127083510183967456375258430261535375134355683761624491427593210790143852646662871821725,232140322424985956785892777,16719242843022486193082768675720205416375367911476247554246898126731914683613507827296778330277554228868805178491585977670159296398208430,568963797081644042127083510183967456375258430261535375132528717408533564499382853255573075715859255766519,8791618351080087189070079655798797133451442508002702268980604376988571028201803575607543319220541203690142987472742368642333402645798940419228282367]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 89421177475953375833904886673841293125480118850341372667644110225119859942267365135892068131154574007602449501074666272817885639781723298499858297713855741150843741013510650058023485964377921415331474565644974486278817345810806671952669696986771404760723602128006447934682032939367654194551373052488987833407659308821255512830232518817513988043917515757440289822589109769576369254726467616203607461595348179256639073353112115093798402952542088868911987218559705430240764005627527400320863289179116499773366494954720124595948316922168706605894305898367645061564667257721588623249064330231392777223517581314636996962692645736702600761623465357061569275066562617866906848001429424633164798028517239285506809689517753212199664210515822916679248939553378019405994586725646957386884658127783028358440021750231465436365171440430886942484000849940865523852601207745289776764301817001037031601498713013884615018610101304851851636469377479879099731565220400444340351900294763411684481881110769269604547910694856111253519045648994374658332610482513437538244046037072545185387665806303642372667912627972296827296080841190775255658586602537798959276595235534606876359302915916626986613619561824406059016551389098366469184227379529187625073640566893274035362652159621986065901561781315245320891791820827626587546930782192967988572381724927568183654762999643321455536083270002634010700100447982515675421628982965869461210840040390372873188064072043031427269915212779303811554910625988699862591169894149897805296867641536611465285974029195555647297854974516356924493356277850938030431287507809556448010620988946673441390732981519793117198011751683025458962340713898852594542552939030778625151698196773721494668092020627944742152015941699731062940542578368760287929090216648374838323662662670405054320877658969943941611082930331086557103238333958639153132000007069885103576477934474956222478197274689373987031706701122462583544198127677655251721018491504944016876023094420263539589090939806241664684214926116408268253998741478109520797717338473127815032097555377014754758204956943905505772207611880372195003813018914098008507474143148882595399406239134446959616597948563626104702197056761752338349570837120286772499539178950071377283832600303123347663489338945939030653886034814589588547613345048690297862006974789142485430394003575663850594448243786160005154855738391985208456985453268739318829307642337393341707034075533371461074456554892518072631536725997681171906675925448754261364026848162763456899756363629907276275901737895045928544664922767186874018823929635828210224517631271688478610940273066925079845945570761904487480766061372473923926872479352105639234904192951032100664532732644045127453502272354348154836662162396776973151766885310485899501876741233484859314225747055543340464282006102700143495633139320999072052006388675258982503173099598394002233431087179996216300657824462215175772863979951288648586937397221754355690187211124277503712360078762219196550875348971364198731508092254)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1287211732179710479923003828034530023187665664093728269,8478221253777206571803741308807841783393300030552377301866146528381383022301995809341895753182749,8478221260740278516580778305732826902418556705921549258643560795879544746680784551862981395328542,38182514079275646919488197507766918674531463142549515058623273744638984916550005465430043097383546297816730152801,1952131423417323941584861722933842920847741154915626961709395814248104538295478433419018740780087141161580119311438752366699617562466,4660951425692827993101586609834828941197745176945689343675720796675843624149243112890123313695991766987157348,38182514079275647587061556087861089198570887892538600535820240677261212136606114744335807759607023505874949877605,8478221260739914243902454727473158577796893574493660913528348366922275011907472986500932357435238,69453588567981377486048909127460115069312152162252077876597132239690570693046398476317471115860619111,949721224271989559229462927654765576647484577242666251781404755038412421537420378906102685627722267471720,7780116269236138469207760303347842318215185647129438176776578034901067826594219159276797890901294594685775721,1355839157461726745918863849183249425510255,568963797081644042126658521708353142060806641886901630143033745560904129309791613047279292194549993156464,536890516939992131396125524961951911151198327865233618173750015849916137203271724499344748938129289021325930492178290,379282492154376138065105277681883861360902803629191199042530219911799283710088863333266621398643635680046683774889843,379282492154376138065105277681883861360902803629191199041525883634137414787875134367097403202235808185252294063927156,65538393181152750826152888050720929133738253993462277356827645188947969291777099336892877973732498188256214626165,65538393181151383761075101232003976291470790193365766186010422107822140473057375354579843545262534049292064239478,536890516940003330119836413980517414321416147703357606352664603185106998500128686494739635233517686868347271575089016,2562385144524194607631952396153869089817423694207271751580782691504552457583520652598456802168669410804021522794096471929,171958756179494520633106055407964123769396844109796885220457716150085748733784443094485389264837290823298444189120926169140670333,69453588510942876236164370325726701911719560826255514900868463235728230140060187770635527633007390609,949721224271899928152591765449140929715825822578324963443647796616559434290848123486088516663183329570706,38182514079275646919488197507766918674531463142549517870813947927323952077640399111561434386860746034195629977491,8478221253777206571797408487027185293163353913007636561003621595734195882529118711954695295971220,8478221253777206571797408487027185293163304873150328852560154128629327072635242912302785420701589,8478221264718864407859071442975884887593123426725198465022342535403256561826060527963248399593366,68544527687098608882677476704307758700796420656667512801844866043913189126925272447419991257042778591514182397847,8478221260739914243917835462509821990334198449652769885331846387588316982679728442164257207988121,8478221253777206697796389907373860797559491499849385537585133905985437124175258746079262537789339,8478221253777206742266886652568277924980588135140847382243269320380735892968931449403471076372381,8478221256761328352624161590230100592622473985236018817578727830920276143028354601142409727422366,69453588543536945770116610911391984064862564508694534020031594925378526139223361548881027067021471647,69453588600573953107585991847354318314033870405468514799331823969501745193773538830167831560212033440,69453588535388801864882422612752901620409341305448400116033382290397167609362832305543055973202112417,69453588535388801864749028316700119030215834037421750885437855060718839278955564052241189924214255522,8478221256761571208496721060422836450874813515186234901837338297635754693259899894244889065533347,8478221256761449791690956952355903984505637045254569751409897538915676454984291212727063740002212,69453588510942876661301067957552420828695807652364802389038653349655547599375185898601705314103439269,69453588567987345790104067159886443013959949946611430486907521897820110609497532456430347009784917927,69453588567987346032937678688102576878892688299551293817208376779337550765974083673793382660435980200,9926830973802111146294755293351270405929656956163440396452663764757935585222994310949347055128223139361828777,8367251914929029404623715357334963357430352953191223531528165509137789628544744911074291214631760341470654381,4660951427880178972670586372287739995641602794180121160154252812311047020286378568395542539408993284241076142,69446368038885401280230627495750433444527736293029554346263760261074445508568596933105160331577793703612210327471,4660951428153585313268462862834302774031305464847861268227177750373169129256824176018257602192372487638069168,69453588510942877511218708306308889355960391740522778037981216273763391150720913714169215486888357809,561516770812749880994642771810022725806475234209380972069899591130228291168290065492036608863719933876098089116348338,68544527687098608882677476703700630190625283045931254552710416821699146474411905927409887133646397474470300331955,5457542364940466110308552552468913942113311136281207189470919382917805190031538348715941052922902097589444080685088354230,1021393056021589662891826434024380386791542887236605829520515803431667912985319926687569011768209809977272,7780116269235571097651343811629444554087929235099759664527809136082617472691678338271112234321513544083943353,522114764616317324754614865357832991830619693171625399516103119097841921155670557139101547335113164222302352882905018,44708509834827059239221369500356029731690577643393640106872042388559826389711879003110716852086782469081041961160636578770876,522114764616317324754614865351865112993702253465760812538943870783233568699430620314443915588341076380820499689746365,1408686131861999970442133991251392403545916718757161498145986126381230590093397879368549809008260929161088959997345203367106637311935,573444107586085861766989817151615656361743611961784350165834312955426765906158968148344188192457272438720,68544527687103256957353853980836962988774645271943296380548291149122345710729981704086913751829810726826254905282,620619780107341603640916986545377052415609384794308491992360091638515239871440120444410081955228046483635304315072451,568963797081644052571599975624071590039895249904414862464066721019032837011465959324327776210155905068997,9247955383469784305899402784343804540403565776505952571361289706271901872569883096703533690600733805113356230,69453588510942876236164370325726701921593391688244733206674865026852438106560477047906046079060258759,70000501414317121494163973722491356849879218682157291626538187753485742966016001728526549736975609800,38182514128550852534594472335402079188951382107318765952353908567298517443146435641609807567069816398594271457225,7780116269236138469207760303362660991318718414430728435236570454963081518815246030232112677576492678515896266,11539956793568007478265761082441614832772426144344458017020499952040825733003812845748873858964537592231794281807555690588297873575751628,69453588567985853577538965240710693957385556259101091943330132895531678022223370897046545870960570318,38182514110634261729027938845856616675770177179440883861790906310128052942182891500382020997099596764082954416081,15578148468979770443927650657152978,1916619181397897586981100529341412615925715,38182514128550852534557805687828058439398550152333846635618372857489701856327057813254475551404692743639902826453,102680481453307633875054341325883136489733688471514,2562385144524194607631952396153869089028184809439503744872058841157875561364963764285376933737796571879613486089860394972,568963797081644052074276739214284947884498191413010954826736359730440057188514128759371710004286900514781,38182514110635902333957751418447532835068453409229706696862805566035359042053248532559944885638290493368610959330,568963797782527026419562203834108761760099913047839829102592573648258887456734716881479891604562757398500,38182514099435538084900750798227923954985202501240514556196550485293596798331869099410833158242021027130091089895,69453588510942876236164370325726701911719560777209666532483884633851354646965177690992810402911465468,568963797081644042126658521708353142060806641886901627148051515260551323775073917685060093968298922848255]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 352398106589623175461260913333596894465601043401149451430768805989054039310080863887940066040480241093957129095074117631967150359246551285693646186430621440247438606907408794290720103347663668515788971324882051175190874760735577362762985879373637694552892926610726487117778599457389162350058145408507568971123616314772241394944526881556413647222143153001564023563910869069848718756100269855669155976467660880591746236371736707419746840753569717662565857999459177782749088114838307821717978787821749403497036752862820923383627338220474515272082527753086127962180802769578122268426747762314954809584281579647850885401420493278071648917200015718788526055205749102718435648406571580029094136847084211329483337572948404041055278473631761238886958933986446910010065753844785815934672031990009630931953624291285085086896245276002758274298855172634458264546851973535463589411100333854270392064944813963224395616243257989599950734607539871666415703101653265951261184845349753545104310989652323307458771799195613944421655537472887126370836872867127175640897729589134850304935001868260234348618190299744698392048334690188190238045494853337717943290301873855619755053001308949603849086703622923256776947492759940748118572299692883324564462122125902362133092921535994030357663768263579973067034649314787330367107730806304110658942651292136908331922852048487275243337297317544436557416869573887814205818073473342594969356981020488910401358829111774106876999790468058927695751140663857530807880486126235142186348611674563846170200691251127842637298627244572072456103815187871068692549600799308670975493025794421546207238929002873593604338390237281319749836804024568794547639573884603541417756106093728737250816611649143102119439353316217960996514998130251222450077412351653857894741949924600716597206116838427118426525604595783715365686014697357591284169786446117405622516006011332421482195005266672902446582107677307816104246139642539151272380340961342223281811993612265259569499857214933458300878472185490098984367641614324348616749214256264778527279473851311956249354373529360114934755548589081087271353454664778309754880747307711324923371832279547213483068945885643436878182933732954659446803660946903608199348901988174196262407698504179482724682693506807086559950693459198100673285230799427113089518891053863710307584125772493779969695772469178934565329864634932988500890343745410305851947610599218146677761590840631950252135365618293177390325597638858792310447962591666067241610712785119596497723129507291233831944088815232618670995819385033052683919652876942829595567986019209758285541250778629112812163837986848613502004907332845941014040662305482996914975564598006926924808066626144935618381609408487778465964849585507485626497688640609967919638445928494581402524599645442962355049037452655153032366063282890760308915461604941672259122919407597783522646936387321202238950168165997787594181381524776865766569892374291763701314624245649043615992919420761494486873182908463214591032605887706630702222700092412575343006938099025770893556871550313539004641666808581020198069776423952312302039760043005593984877461087334078503891945827716791861210915012678900982318941402160613789050844)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [9345978221269749163822756455473297720216860851598468303467350052726757913650490493797732681101321,1434199662680995583034201964961198159230475019381152278461148705484378836547412513942654791707,568963797782527026419562211248422521768658708749654664167915714834000602321671604861443259496935182151944,138856393785606277432975189495317821820129042542858,7780116269236138469207760303362662801011864953610878736888727591420001884561637860801464344490366007897075979,249136132642961832777899036939743241911759494416061752352706846794686759152521288695371046677400970366713858854681010100808823054,8478221253777206571805550560202174848946793327193138050426353871891902498358883730598409711759632,12316335193099389919220394381879942340303208837069899507835582955875363012987871194252411293249809,8478221253777206571805550560202174848946793327193138050426353871891714325426364631208026158772498,8478221253777206571805550560202174848946793327193138050426353871891714325427545384960530789282067,11114842485393877997873194672159569275839187543244282324740372051475364417236260884864495119347989,11782338434119162398621638955337554311652532706480736315348822553919808081542711056746670771515670,4660951427059959950863029907218878609195568292252446940146822752455588521371768326534038741275403006320423196,312791155337426099564447313983626597781760840996033171981452495258529731210493413106335475413168722300912259666391325,36601799290461128536351,1674864454005151669705995291634782255677639019682536002048995728148977229908475671807573254614461592056546712586122757996127623164192,35536035486627599377130288766036549734250618403170605005407366519721945912034543991151911673006612903392641801980658902479139,8478221253777206571797408487027185291957954196433438492957104666902224637339758480447082722341172,69453588510942876236164370325726701911719560777206673377130630947333897498501711878778461688590086618,4660951427333366291460906215610577300493198427650711197086658200381470611527839296763601850023807513838858719,287035627364606009786901069407802149254942398587387016657868651595725607774990607635683114239174969018205199440952879034021294585,2978205385583129329906614592359530751445906624456450842388571532727353622319253558489994134553804226830085720459030425723821508112895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 770151441226963076020687790601900757075124671809497025862796111328062011418288699460467922399919403949859478517664296653626085497801329194855304536940044646437304670990901543791258019693259613474581910951016747077005878523108747565558103704958732165265245208956276045131252549860154958286882350122681647459007843294816049465722458940254410355664597468690594240016168109743297078867215768579756207316144035893659235492769299191176784033133558819662291150940078865107007184939184074514783320094555181142661201797017198282814656705669295189981875164279281507129220952628058836315653258334875637857489739587338659095341534503624571743609256493838079058043895582230361649403982218512343196114696216804684805280097071276485946345335429107164399358684799305456738737534867819419005038994293573660242023258875655972814540317659169009942349302512284228516534224353873178337226248106610364243355258855573524437612220629303655711756557448788022713069869193883820204935250370706700996318614770164818695811009551832299083537071253054394499930721127530386646037284968627413508209376044408537194206596515495618906022192279128558908489644338965545562601223255464963012577043009980650934771366350342457324556581684090736672219110009359043261302660456636315067482356274428838745729079571917069766690629527953238683357077354341499118440336485249348302848291600472742904049036968470954807481992694357744309979415983532516787132238387621679135808883572301979907199744098128778463159100095572453626343560121888136816014812414613287583162047659809847594010698109177354559234716810693041716228851711077473546906207552221958860879016736436224262538764604395013824189141200448211343324031358611760995006611139213678865937249378743420258876584003832894666787926791146671569055716479106432525036859342909205657045309826453226584698918774608977388048222829527418540503146122476170822918405481351730304879117677351501123320828660441025446823478537977084064032742576165861110689847654461693126354499182807794509750387518671264430807497404162171601483498355419189173115981645542341166964639182798486676822179650367498834748704445336035170668774438650422776227964728394788709575295417745293366750871980388587109525721566882936042188064014791269189555455333923077623028345319768883388236503132883601030714824345973914230451940148870283926801940368871725728846877210181827461922258886962768302406345339928622212348830782242945691403178448569806282916398660427205653984728275264531618305161742895996688512430055245790207117985688466287315448781490474597756612470823419220461209844175091392528202411801994950516583471763550401584468885553831719432494285735898659307848277698861143741050889746274751363057087079117733164971853411972162449780683182380851909575326114721022389051954463846330797753739325469591672637062592853574736836750813610461577000700292604303939550825621507125848034467361717227076076981455409352014699866739091637808390133929698283837929868749220770)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341539639332470259196862983484446375879592130907227536270154667937768756208359027609]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 410 s17 12800 (Replay.Compact.unpack 410 12800 12084559891083049866648079944121498676342891860169853215810198582364702739549666918267756194798718035301573483128824787682467950411141348419447662368921817718391625909203766918226011811033422735236557543621213807560003478697248145857376120995396373229614433571291593009104009978464868593772068303546051793384888700538420813889153902157923338527319465338966159823690203062280232726998194717313611076326168097776671780163970930295635867338229591419153840564189514352260345588587962379017744305425417421361896439653794583721470764336206173699290129557804030591608993242636836093998970740019313286231479090122115792357929512106263855552548850543095812493203822083020533057259023756067940340956009199545294001752767783625335394252933671670403414341085795112810581491767013748629177985993986556873066569779986154842734226206921866030347340468949943123590835311941502397343225662220047418519146037502367911920698278864631600562504651011037439846655758042803227871024083766058083299261641728997150916554965208155964935251081410773723219422678993059865091237803125998263832170640874646264850849692441103313734281721805253038838146437312347524699294576500102985124333163118871998762445982362108604562514843844929483019958084165984550956105054436516775178880048647978356895896017040607754057937670473628474627162386257144593569169111826208559260485307645527886203833403949676504469929929727466927148842162548619309944439596562157685514861762007932823098214212472567954844019738274222575332036459212315317723033312406669522515149105148141908441916317068993743144043181932748506042726671754395600709131250363314213097824164066173303751139200418948976598148346198716733449350062108717275749263809573811408373539069364540569381062444523466156527635751557210037942940583901702082095353178565066818849886653986691592757277479330743333678596739550995169051818100930764984984112318744716710575594307206565576016734940309587128362806057240736733909667659738992175051984919520659032113839978242267411963020862433249402950600474703502590176819966917475681813879817606150524950118722231549697702098970152153898316229620547750480413309202812795278367643269932644850468737777047656996010845423343599416688763892756)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699973512212142044922878764097217330795311010917605167396683784 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13209
  rw [show get s18 13209 = 32566525340634699973512212142044922878764097217330795311010917605167396683784 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699973512212142044922878764097217330795311010917605167396683784)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699973512212142044922878764097217330795311010917605167396683784 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699973512212142044922878764097217330795311010917605167396683784 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=192 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b36,b39,b48,b49,b61,b63,b65,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b36 b39 b48 b49 b61 b63 b65 b76 b77 b84 b86 b96 b112 b113 b125 b127
