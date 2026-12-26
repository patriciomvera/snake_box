import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (leaf 4210951) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 18143619719177) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 18143082831881) (leaf 44531361898505)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79715733987337) (leaf 44532435656719)) (.fork (leaf 79716807745551) (leaf 79716807745545))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 4342037)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 65426780774423))) (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 48929945329673) (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 698225385127853240133640929290) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 33537051025429) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 18144022437905)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 713101823203226734181224775696) (leaf 713101823203226734181224775704))))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4342049) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 31339772715047) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 34637770711055) (.fork (leaf 61026049777679) (leaf 96210421866511))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4260143)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922))) (.fork (.fork (leaf 31339772813363) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (leaf 4325685))) (.fork (.fork (leaf 4358453) (leaf 65425170161703)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4325687)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 33538661785629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (.fork (leaf 70927023349823) (leaf 35738356260897))))) (.fork (.fork (.fork (leaf 35738222010401) (leaf 70922862567481)) (.fork (leaf 70922862567457) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4391237)))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630687883271) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232641437767) (leaf 4260167)) (.fork (leaf 4342087) (leaf 4391239))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 58829979623499) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4292941)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 4342095)) (.fork (leaf 44535523155985) (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440))))) (.fork (.fork (.fork (leaf 4342097) (leaf 50033618231379)) (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603))) (.fork (.fork (leaf 4391251) (leaf 64327135158293)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 66528305946709) (leaf 4342101)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 851768033450251791294591041608) (.fork (leaf 4342105) (leaf 51133398212635)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 51133398294605) (.fork (leaf 861672762837928402911926845468) (leaf 4391261)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825364451415) (leaf 69825364451407)) (.fork (leaf 69825364418639) (leaf 69825364418591))) (.fork (.fork (leaf 4366867) (leaf 124801751228515)) (.fork (leaf 124801348558915) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4260199)) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (.fork (leaf 891386950410734484999266664520) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 59930162339885)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 4334095) (leaf 64329148555315)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 66528306159701)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 64328208916533) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975260727)) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 70926621139049) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023825007) (leaf 69827243729007)) (.fork (leaf 69827243728959) (leaf 69826975096895))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 4325759) (.fork (leaf 70927023808577) (leaf 950815326183445870738781503552))))) (.fork (.fork (.fork (leaf 4227457) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 108312969388163))) (.fork (.fork (leaf 78624276406403) (leaf 109411004637315)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 114912455172233))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 88520417992845))))) (.fork (.fork (.fork (leaf 88520417992841) (leaf 79724190703633)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4522389) (leaf 1005262323854377006304043515926)) (.fork (leaf 4473239) (.fork (leaf 87421711769627) (leaf 120407060602907)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4522397)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 141302345244833) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 128105521160329) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506027) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 105015105904783) (.fork (leaf 105015105904687) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 105015105675311)) (.fork (leaf 131404458745903) (leaf 131403384741935))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 132503030833321) (leaf 106114751766673)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1074605100974805312646807699506) (leaf 4473267))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 136902151184565) (.fork (leaf 1089462195056333739222426124344) (leaf 1089462194798065810292098662456)))) (.fork (.fork (leaf 1089445269836591205483652775992) (leaf 141303955857593)) (.fork (leaf 4473273) (.fork (leaf 4522425) (leaf 4555193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 106115557187757) (leaf 139100906021037)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472877) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405487)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743)))) (.fork (.fork (leaf 4555199) (leaf 141300197744829)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111478853765)))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 119311307448517) (.fork (leaf 4473285) (leaf 4506053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 119311441666247) (leaf 128107668906183)) (.fork (leaf 128106595147913) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 1134023806189555049689116655690)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 131406606491847) (leaf 131406606491791))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132506252353737)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 133605092925651))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (leaf 4473301) (leaf 135804653068487)) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351))) (.fork (.fork (leaf 4473303) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136904298930377) (leaf 122610379350171)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 139103322218653)) (.fork (leaf 141304224555229) (.fork (leaf 123710025195727) (leaf 123710025162959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (.fork (leaf 4456927) (leaf 4587999)) (.fork (leaf 123709890961569) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606032564323) (leaf 133605898084451))) (.fork (.fork (leaf 133605897822307) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134705544192197) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 136905372803303)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4506089) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 141304224751861) (leaf 4522485)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556167798)) (.fork (leaf 4407799) (leaf 4473335))) (.fork (.fork (leaf 136905775456441) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4432411))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 99515533533201))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 98418035154991) (.fork (leaf 99517546799151) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 138000722780211) (leaf 138003004481621)) (.fork (leaf 138003138699351) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 12080734260) (leaf 12214255627)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 12080930868) (leaf 12214255651)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 548899))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 3088395) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3514507)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3940491))))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169867) (.fork (leaf 18858770448) (leaf 19932512272)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 21543125008) (leaf 23019520016)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 26 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301221392) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475))))) (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3137683) (.fork (leaf 3285139) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4169875)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 62 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22348496920) (leaf 22482714648)) (.fork (leaf 25301286936) (.fork (leaf 25703940120) (leaf 26911899672))))) (.fork (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2547747)) (.fork (leaf 2629667) (leaf 3088419))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 26912129076) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (leaf 18322210870))) (.fork (.fork (leaf 18859081782) (leaf 19932823606)) (.fork (leaf 20335476790) (.fork (leaf 21543436342) (leaf 22348742710))))) (.fork (.fork (.fork (leaf 23019831350) (leaf 25301532726)) (.fork (leaf 26912145462) (.fork (leaf 30133370934) (leaf 30670241846)))) (.fork (.fork (leaf 31072895030) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 34159902774)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 22 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 42 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 19932905536) (leaf 20335558720))) (.fork (.fork (leaf 21543518272) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 29328146496) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2482243) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2809923)) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3940419) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322358344)))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20872495176) (.fork (leaf 21543583816) (leaf 25301680200)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 61 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 26 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 28791341128)) (.fork (leaf 29328212040) (leaf 30133518408))) (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 34160050248) (.fork (leaf 19933020238) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 22348939342) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 30133567566))) (.fork (.fork (leaf 31073091662) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18322456660)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 21 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 38 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 33354858582))))) (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 19933298800) (leaf 20335951984)))) (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 22349217904) (leaf 22483435632)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22886088816) (leaf 23020306544)) (.fork (leaf 23959830640) (leaf 25302007920))) (.fork (.fork (leaf 25704661104) (leaf 26912620656)) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040))))) (.fork (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34160377968)))) (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 26912686200)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 49 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20872921212))))) (.fork (.fork (.fork (leaf 21544009852) (leaf 22483533948)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972)))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (leaf 4210951) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 18143619719177) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))) (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 18143082831881) (leaf 44531361898505)))))) (.fork (.fork (.fork (.fork (leaf 79715733987337) (leaf 44532435656719)) (.fork (leaf 79716807745551) (leaf 79716807745545))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 4342037)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 65426780774423))) (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 48929945329673) (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 698225385127853240133640929290) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 33537051025429) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 18144022437905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 713101823203226734181224775696) (leaf 713101823203226734181224775704))))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4342049) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 31339772715047) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 34637770711055) (.fork (leaf 61026049777679) (leaf 96210421866511))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4260143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922))) (.fork (.fork (leaf 31339772813363) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (leaf 4325685))) (.fork (.fork (leaf 4358453) (leaf 65425170161703)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4325687)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 33538661785629)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (.fork (leaf 70927023349823) (leaf 35738356260897))))) (.fork (.fork (.fork (leaf 35738222010401) (leaf 70922862567481)) (.fork (leaf 70922862567457) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4391237)))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630687883271) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)))))) (.fork (.fork (.fork (.fork (leaf 52232641437767) (leaf 4260167)) (.fork (leaf 4342087) (leaf 4391239))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 58829979623499) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4292941)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 4342095)) (.fork (leaf 44535523155985) (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440))))) (.fork (.fork (.fork (leaf 4342097) (leaf 50033618231379)) (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603))) (.fork (.fork (leaf 4391251) (leaf 64327135158293)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 66528305946709) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 851768033450251791294591041608) (.fork (leaf 4342105) (leaf 51133398212635)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 51133398294605) (.fork (leaf 861672762837928402911926845468) (leaf 4391261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364451415) (leaf 69825364451407)) (.fork (leaf 69825364418639) (leaf 69825364418591))) (.fork (.fork (leaf 4366867) (leaf 124801751228515)) (.fork (leaf 124801348558915) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4260199)) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (.fork (leaf 891386950410734484999266664520) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 59930162339885)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 4334095) (leaf 64329148555315)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 66528306159701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 64328208916533) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4243829) (leaf 69827109511283)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975260727)) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 70926621139049) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023825007) (leaf 69827243729007)) (.fork (leaf 69827243728959) (leaf 69826975096895))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 4325759) (.fork (leaf 70927023808577) (leaf 950815326183445870738781503552))))) (.fork (.fork (.fork (leaf 4227457) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 108312969388163))) (.fork (.fork (leaf 78624276406403) (leaf 109411004637315)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 114912455172233))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 88520417992845))))) (.fork (.fork (.fork (leaf 88520417992841) (leaf 79724190703633)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4522389) (leaf 1005262323854377006304043515926)) (.fork (leaf 4473239) (.fork (leaf 87421711769627) (leaf 120407060602907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4522397)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))) (.fork (.fork (leaf 141302345244833) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 128105521160329) (leaf 1054795642494563965795006758954)) (.fork (leaf 4506027) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 105015105904783) (.fork (leaf 105015105904687) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 105015105675311)) (.fork (leaf 131404458745903) (leaf 131403384741935))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 132503030833321) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1074605100974805312646807699506) (leaf 4473267))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 136902151184565) (.fork (leaf 1089462195056333739222426124344) (leaf 1089462194798065810292098662456)))) (.fork (.fork (leaf 1089445269836591205483652775992) (leaf 141303955857593)) (.fork (leaf 4473273) (.fork (leaf 4522425) (leaf 4555193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 106115557187757) (leaf 139100906021037)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472877) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405487)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743)))) (.fork (.fork (leaf 4555199) (leaf 141300197744829)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111478853765)))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 119311307448517) (.fork (leaf 4473285) (leaf 4506053))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (.fork (leaf 119311441666247) (leaf 128107668906183)) (.fork (leaf 128106595147913) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 1134023806189555049689116655690)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 131406606491847) (leaf 131406606491791))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132506252353737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 133605092925651))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4473299)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (leaf 4473301) (leaf 135804653068487)) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351))) (.fork (.fork (leaf 4473303) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136904298930377) (leaf 122610379350171)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 139103322218653)) (.fork (leaf 141304224555229) (.fork (leaf 123710025195727) (leaf 123710025162959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (.fork (leaf 4456927) (leaf 4587999)) (.fork (leaf 123709890961569) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606032564323) (leaf 133605898084451))) (.fork (.fork (leaf 133605897822307) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134705544192197) (leaf 131407277777123)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 136905372803303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4506089) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 141304224751861) (leaf 4522485)))))) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556167798)) (.fork (leaf 4407799) (leaf 4473335))) (.fork (.fork (leaf 136905775456441) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4432411))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 99515533533201))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 98418035154991) (.fork (leaf 99517546799151) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 138000722780211) (leaf 138003004481621)) (.fork (leaf 138003138699351) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 12080734260) (leaf 12214255627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))))) (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 548899))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))))) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 136352864600136)) (.fork (leaf 138551887888456) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))) (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 3088395) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3514507)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3940491))))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169867) (.fork (leaf 18858770448) (leaf 19932512272)))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 21543125008) (leaf 23019520016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301221392) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475))))) (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3137683) (.fork (leaf 3285139) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4169875)))))) (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22348496920) (leaf 22482714648)) (.fork (leaf 25301286936) (.fork (leaf 25703940120) (leaf 26911899672))))) (.fork (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528)))) (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2547747)) (.fork (leaf 2629667) (leaf 3088419))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4169891) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 26912129076) (leaf 30133354548)))))) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (leaf 18322210870))) (.fork (.fork (leaf 18859081782) (leaf 19932823606)) (.fork (leaf 20335476790) (.fork (leaf 21543436342) (leaf 22348742710))))) (.fork (.fork (.fork (leaf 23019831350) (leaf 25301532726)) (.fork (leaf 26912145462) (.fork (leaf 30133370934) (leaf 30670241846)))) (.fork (.fork (leaf 31072895030) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 34159902774))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 19932905536) (leaf 20335558720))) (.fork (.fork (leaf 21543518272) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 29328146496) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2482243) (leaf 2629699)))))) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2809923)) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3940419) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322358344)))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20872495176) (.fork (leaf 21543583816) (leaf 25301680200)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 28791341128)) (.fork (leaf 29328212040) (leaf 30133518408))) (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 34160050248) (.fork (leaf 19933020238) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 22348939342) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 30133567566))) (.fork (.fork (leaf 31073091662) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18322456660)))))) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 33354858582))))) (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 19933298800) (leaf 20335951984)))) (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 22349217904) (leaf 22483435632))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22886088816) (leaf 23020306544)) (.fork (leaf 23959830640) (leaf 25302007920))) (.fork (.fork (leaf 25704661104) (leaf 26912620656)) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040))))) (.fork (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34160377968)))) (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20336017528) (.fork (leaf 21543977080) (leaf 26912686200)))))) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20872921212))))) (.fork (.fork (.fork (leaf 21544009852) (leaf 22483533948)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972)))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [186104251986542214890497126556064026628,36348583872420101510567642270797832,337644682622688423273183280481670402057,337644439144631823594504201035474407435,20771693305280312827445610525757455,2535586541190792238241093783568,186104251986542214890497141950568992785,186104251986539797038821883895200616466,43974660955555465882030788471492627,4476666847251496850742612987924,25152079700950013291950002081042453,180786690887054981592196098807461842966,22717804197570936019325552790081560,43567507215594198805125342282715166,42512821916204311943080085215842335,180786690887057399296261342489443831841,206045106109574001498458168018311352354,32886730854116157514563312765433374896712696565798,36348583891762914624401709066096681,329669314529127012267222960764056244266,40161567950068951842328705229721645,334986226631124635566015799560618381358,249914984625695158228618696732784169007,2177945403340812686520137377560824216293424,1644360053834124851059899494347431228936241,22068687851214777970012097658523709,43567269502090665129625028923592767,1481004571746774251303190768474697601945665,20771653696034759424101890259423299,186104251986542214742670987781759832133,20203191553824763773782839824879693,196739373710084838569004015051107209294,4753999269073820604872522731599,180786691055414826935007800800579948626,22717804196366732980586532435136596,3169205089899514502266808701013,334986226631124635566015735788138664022,140940972119,110339657817,297766625527204496884829708158133866586,41216362200273177183272971102195805,337644682622678749505226878858565652575,24989711405599679413259709092335713,147387617378,42269670743487100654289191162679399,26449559607646075569163022626820202,149531234411,129667010668,146314006637,139865002094,136650199152,212692057483959033993285391561339703409,310727143239329597863497843,310729357443093595971653749,272040336582231908244263030,129667797112,334985983202574757716887362800646361209,132936917225050015233592523580498972794,3288099320137791868688260272251,3288099321908733349556975439996,3268289863133344097525284802685,232140323415797669238149247,1393956765137815488747451103605635253276802,212692057929625910616795628322530791562,6154882267793533346930356730734165266135311712500276596877,2206991148294064896001969964121238533673771585601999573134,311059879040742439877716464795069845648,39674790119581311752153971198857362,33208120983179205939347,20528096407647412101169656234512533,42838212047354374015095657042874518,20202993461656632660168403024515231,170160738040838446568459869802175402144,206045106109543777467506054760994902178,25962752021863400093065534578921639,19797345269583599251689457998794928,200727545010068634460472869235045372143,90621219927781504791342449525049398068168548946192,1644360053834124851057981014944967000494399,7405904491031576252068858053379868078527604459535800242497,36600988642528737661250,45200453864119479017778571668486270185622900774083896592863573,90621219900544957002248549313181153279885924503898,35569592367029250036059,180786690887016294932716542378822078812,162181475219470175152569332468890636643,196739374185455023761037313553412002149,24016036828635119678110564402598247,20528264717921630841987060077302127,544818953456525162568513751237198428756897997230739927,3169205088866370713557492830680,2177964678688214697677821434983189379027417,1838055601256762775962258761731747416235657623413585698031795587341255295397302751,149555675062923970888701316846254199264,165508114913033589042080036710906237420,20100217652324572091843672629736532065638961666626837876672016500620792317,20771693237575301318134029598888447]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 43375484578111633262229891851715892894174736371395383462864025801093172268769765111205201065634001058193722583194826069662825513952511807283914585557579676347212932926791313061997903323201985376616601963144044356307106735216160421447866496221859098081073104509963788556056426722775271870595348235562999468629832441341427781269118945795915691613914920050753460483254622962529730232911127934782150022004006450280967072399183075676963610547238219546885092831891093224388210567561454940027799953112444387170613908409112865111879369557747701948265302415869882947600705860527549169312476537655751065955397576597212428685849415032236694835694134466444343059624419737581122230858399964868293413203104415384870246886841162153684078153533964233859219779964606814589093239167405642261681678559165129349096934549200208980839119766351923859546160460925594676086080104385378640517685880678582348181028083782674898828110148008770734879852702690070145697228382208820526414535285541212699957244809839886375429774917001937762008301401086255088167013840806606862585361971094863904571143054909202379964103495472736633751765954660918669279102085791800104800470516076410476221743607077353726754822185980717204428012719441190087818853300648460403170629450140751399256948085749049294247409654765604022743515001706373156575759188779751040985253064160700110891467386525598781952481866992657396126296465784617490058479776049066472516895191567160125026608683627497497231078452211467121004974880781947804055750380052577538145103700351432402632247611275239006835877665696739552201726972059326329790259652331640784016319612129332335916929648762740021104213519209597614041271411767214983481927604283124632610418226138044423410455191873675790857853464821676614474334205261053077188110329054766021684368814304339714893745387486273108598737227674470334057765829686603827901909862612413398632590579149702960399103991379304334480444247463238679903687323332443446253014168856528376793356966038399722952058911327347834648603129326815973564465763807826076328499076167569548798036683789659939190928894348833478673622890699912560548568517396846826156141268854329066269236301668465082506874442740219501279192032200595236340160545254175481846735502410430469989020093518933607418704318270488347808033918988197731420011785111435977401371774677468759534624564596975785337939121531025710993915585922446920029980841976519670230634917552300069462845560335398954811650307204763448464964015315381517079389639811195674274412379545916288916377163101177459153474878122079791448252468704141328891920238310071886070410282399636856765793854937636703763783159555909241970519658050443730207093305464290805837680340688127350028277689494227762012335906546747535066234399465080096556271717639071720310688629049647616369863182367798907234366969234000898043947769841927895222105704011131939035383663818439002667128054324412739586299802705974490444073339982677773759435591971006252727455857601154459068266840256906576590196215014396059017473170205943880724081309098056346862117363456677191719849430582259855736357872904915262441197996390939990382477794113620247170722172920262683933862125989221656556195764947291155169277385468756370261722265882482130146272397210042767004396418556280441790829687559576880630)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265862476172014914599720371987679810075,26936109646286007343011323707789871,220668399459944399538034935507264639538,43162096766047774152942870219264563,751328401830199965595201289394025873053751355124290232,43242750948432238402841872903017155,33207904783999414309844,337644439144637868223602263186231661526,24649494089877461479490614969239760935414973380302683350276807496782285020104180732887,215853706329770883851402801295139375994130246596175914978185152134268092270500354449314776,203917948529947878969593431113292717724230410103166636918280974138650293972409551650132953,200934009111483730920645024498972878194024320854448434675202881503674441295981638460740570,191982190856091288099299156315376007296761538242520759987310575896796843791480149273318363,1898643864738890218983207851237196584862384284238045321694798623960456040286792031649734431708,3723878398533908730527130325983,204715715329584574506237204186199102434,265862476172014914599720371986606068707,329669314529127012267078777397937968100,38182348963055150469340313706390057737955487596324880658339711795893043349720338077628370214629759114001904669671,4575694797429831507103958143978,22717804197572706780649241734026219,337644439114907962696301496089840587756,568961336658226705630724336280419932733465934837539803680384017769180928560891879988704603480126692365294,40242836246231324739646833957540847,4437082994599965164110731023344,36348465030176330186136438178845682,69452720729527965731146636766414245181479551772342466702691967049202790248080086408341740982831780852,38944762046103104066176506045404150,25962752089563983807211123655054328,4536095224758220198756466627577,4952060006904763897976056321018,41657524977320113908159717963498964063937754141694,265862475864986437616289381858599736319]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2508471833788513700530460555971348887622752706574639721798426202316560797246015785446634847588054504248562811244339241454340857720304757610848791836386135508275264355302811493631510076338712732943453198005380983839568252784343710365329322989934235103598102428078041409809247435498112288264027700535379687988935895319703286453177974304206586452593966598564927494197406496420301467421217873905935482343064853032965936963840929949531900918687452623067247243438486877411852272042897022905608377870479857956468321253018198155948708009474003128773549320808835445089811103581210157927262330720354319103609871070719428854280286126358930533494170873377405732039261626437729861675465922388121107424293065834081944762424989065962719713921672952552028202053057352392519796730520676269598982152169362037055385504332566156161140460707764933526748542563690759188334274456559436058977569381584638764227018292063582305112222146282019173980672567295497156406892142625836455315907382666667741593432968413850223649338920333014268760931031704365684132393921975971805722269681792140346453795905124522820186402533352794501038739701126117285227902934487226418063159578029005599461570012309474215091177761034957503865696076084290125854382917246587884999004596763219766616251089849073369013826173551819529058075898454819232346690206280012260032335831226859087012874958070425015261889193658945850504615850956226997477436276876124093091029101244429468913521553963392939107543316321599154487126763785244187347360774190754105725541632829086112835343108072905222328373919091336832701909664643799480685554980674903216871746130845788691228990086750595975922962642452905928902865710253382864451686237851804818500791273124452064405667076262767758218865938495193875270576007292449619239573554399958076612317952085366977248649738817391608732036592063292575741925747993335526076133649981338968598337403219159613485670225248691829063805069303337847253774892139069330725085771851516837998058768191734573871142934247593206456025850974214818106362266971703792474604204914292155341407793130719385175047720393792368478749264513035276544355466067888029273574174677340234381427682603819040386306701111324203539172353431141858106011884229492384631866603512263746411211668038105897532417164078458703344924663214601068832529601619303214582096881710358157815789580052275364309127322424700208598813197486734220624974714250786748064080199844684284962762410648563740969620114048592576683511305028746830446970657157662423433404316669427387484899290626600749090570959352875808154395996290250587853893425098242852857437864410362363330854415407007288468421965790170819508424335241282979142955862380843019075576362112867183080134632561578137562660045277452938382774658549000671733090699481318675534464997028510956546749689790018289533412707966425936971899494133604302877917191519027336747617547132788090480981090732129276157598009544966847261746456797622983753684233875126707302244951040663308649419169418805159095646213413427022509297892126230541)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3961659608259324773984574608385,827662427258572401453511522205702636180483,24528077284116666372149050842159775170168984479302787435937851746054008947262846243857,329669314529129430118844100839923422230,12163081967999850467232312912955297017197726548513150997533,277024464282164803907869520748482370953939540028867219669629915945527117780623356489471006,329669314529127012267078770800868201503,44542568424457712653901311507502113,200727545010123037155373195676716569634,206045106198739534249954757431967028260,1644360053834124851059899494347431228150824,3008971446518244809508131710112275504811398117712729901156836852634556275793957934,2562387610757273638353553059442701878214520350267886223844313591371855690890423334048386593155615237403414848559028212783,16714210981492461002214066117612593,999813279286761791826310117152228161210990778504025140,914780033428878536263248119037070944769078,273045878390886510770626462763307804233135890822488437930106204130381841804523089485206584,2373977959347879584934389398718513078211646,3941850149484205748954369037375,2674044785497858175912212894784,24502874109260193320881697697502274,148460835907,41216362196644038415060470910030917,26936099741556029352577140663915596,1481004570367263352856031381048371540399181,50825325667942493344613559826169007842621367884565773594399835,30506011848043777960030392468935773,180786690887057403723516010550748517474,271056585445269075660570034613113531137791990460808578772743611019226826069101557347095652,206045106109543777467506061348937241702,25962752096817538833002882751960171,42837340469862738669863241236419697,43486615319706200879726026239841395,274537848100137582155657710350141277018495183516390012794826858857478942548189290975827064,45110475893359959425771834543510653,45434994447018386152554990564086910,138791064703,138791326848,138792375425,138791982211,41944676733798531495709248820712580,139867100294,42269195287456958222492404841288839,42269433000960491897992718200411272,145238234249,145238627466,145238758539,145239282828,145240069261,269067292499608217633383404778133237512332241616109656190582492315236565828422822480942222,269067292499629929091948505620526247777390165857619187902981755111654188081051423844963471,44218049870799285927118155486925969,140937827474,140938351763,140940448916,42593713841115384949275560861865109,142012093590,142012290199,42918232394773811676058716882441368,143085311129,143087146138,143085048987,143085180061,143085573278,143086818463,143087015072,143087080609,143087277218,143087408291,43242988661935772078342186262140068,144158790821,144159577254,147385390247,147386504360,147386438825,147386045610,147385914539,147384341676,147384407213,147385324718,147385521327,147386373296,147387552945,148457952434,148461098163,148459787444,148459656373,148457886903,275035171336525657339247991755895087593537715425677828799868060037954479792573222987338936,44867086978116139380684467528078521,44867007691916920606535985130706106,149531694267,149534315708,149533398205,277024464282186515366434621590875381218997464270376751382029178741944740033251957853492414,150607008959,150605436096,279013757227803950476491049741069654314341364632056610539391771853099755768673489991603393,279013757227825661935056150583462664579399288873566142251791034649517378021302091355624642,42269848960903835281478738002482371,43243404621879115461828206064211140,159518069715737120298897820064782914757,127616597381139409817474135336864093382,41945350216704183943947613135672519,41863963074673623860926996015355080,159525858200692207160373819950410896585,42189689927937241304551167257416906,44785739406633699313910045381366987,19148456740462739700920826275927244,44217990394058842542234905365320909,44867027501375695995801217406473422,156865131292377609901809105535169205455,25963197756440607443559670334100688,215853706329772697409540779589058119145675561003777134222918991045763066405789989949510865,26936753373896771997326899487872210,1898643864738905046703672689033179044348377775565791115035263714219478514860734370517293831379,36672854840490146402280107889759444,2931508511770125558515583161557,26936753365434291260024493385880790,37159692081219339868212979138925783,32291636424574613711617968346076376,3169281252668908119266956416217,3169281252668872081673844430042,2852329912262680086762054227163,2852329916837526664636671988956,4437086614293784211702045218013,4437086614293820249297304687838,3723878398533908730527935632607,3723878398533872701730916668640,3723869935610413541557664486626,4417277155518394959670354580707,4753999269073784576075503768805,3941850147122770305940413682918,3307908780684068547398021354727,216680227991626147811965585191812044008,2852329916837526664636671726825,2733473164185317259833700914410,4991683760158784831759117456619,4991683760158820860556136420588,4357848779192263241168394654957,4357781079346364821934611109102,4357848780225334956889704502511,2931567749578026538715247285488,2931509719957967308410813945073,216680227991626146631373964474400740594,3347527697054273456135469602035,3327718239459457803827758503156,4991675297235325671585865274613,4991683760158820886948711503094,4575694797429831507103957062903,215350837716757361801984392577199215864,3565412400770423373424914339065,3288099321908733349558586053882,3288099321908679299764377228539,3684259481425906158219733636348,4753999269073820613670764811517,4753999269073820613670763238654,4575714142308998702820921644287,4575714142308998702819847902464,4753999269073820613668615755009,4892646137688395506226247963906,4971874301531059630702224676099,4971874301383395579727426819332,3446574990340905884941785371909,4734189810298395324043813131526,4833217761362263787724288038151,3406956073380423191238185063688,4437086614293820240499064182025,4437086614293820249297305212170,4437086614293820249295157204235,3803107770416750586911036282124,3169281252668908119269104424205,3307908780684086572791647114510,2931567749577900431328611144975,2931567749578026538715785073936,2931567749578026538715784156433,2931567748397308810611199841554,4476666848432160529054062220563,24014927634359034497631122274653460,24015403004544226530929624579446037,4753981135186490356633856152854,4753981135186526394226968139031,40891843652658051479112226904380696,40891873368057206489992163032306969,40891873368057206489992155247580442,25962752096817538851015082238055707,69452720680639102056226073618065908901018761830063779315183018205704477167860831238065060165198124316,59459674890208201036099136939375703364598566099826459122177309,30506011848043777960030395153749279,354244615838900883189965544579389297960,2896650335649181557428597256690425469670697,30506011848043778176203183173145898,38944454997077481061004461380474155,38944771949623418457329287430149420,310727142518753657482908973,265862476172014914599450145013847561518,203386082170886125924148074849304646962,904041075565377933207963107295520395877349276818806070,2232717763825651190662374250668486588879242186031747187234515902378696716459272058628405826872,25513157721147634890832986995585722050992880147189117816739134,303082807244587407241764982834264806720,36997413005813602061590891610772802,37484250257423127868046414793086275,265863855375867962913309200399693518148,372203474579307724337596985681841820998,3288214172222996153545508918599,674819483464267656509252844553505227624992929519532802726492074243674245194726779196189021438277849135804251275105611,38944762012251852933385782236812620,329669314529127008725412001644814013773,1383034495207391056288452791860399761528144,36348613616830967416990247794283858,38944762046103104066194100110497107,212690516020836410021178806148493481300,212690516020761455292052988652118086997,337644439134734347909319220987038668118,1341079759840499971006083916684386130050996685400184153,18290423935186788787812979254442081713655280862962954234675315125918049662202867056551410528261467,4437086614293784194105561027932,160190229374238994456246301436775503198,1937304864022783765156811261900865477808467485381319824735,21410109336719332861214943151164139838624240993,1312283015550531901435028714309740032431468,3961659608259324773984574412141,2236791835778194181945452666376124258399149397349588874079443110142099974287790656818654582126,291386100670714611376067951,2232717765525731069487395807863749221179464706721955405098435138952144726735484684518312482175,38182514110632894630404235114368224236987727479158086713568799906082750407256317458756507722105400938908432307697,188183349548177817431643052118270113989074274938498167961187557799139742586367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 183651408409316186518091381578328105227137266764225684446646730374277875551359738312682549254860582092771830812018822473013012528785801285902685368200521578929961260902663904640545016991227332460859215291532610591700219124272828433139077003560298336235431973346884677331029080304275892919457723844145668928228306527903263005045016265479928732144599638030785671982112031149679541963926042496419348580995388328908232544271269201297051121612231493879708724325091169200960888262015553172174575196269347370917467766704161570188344676465405805403375917881327426983786891809344657116656702655917552655273564415704332880680880235532742915281838607802414616123924291161750777701823413194597139482920139175526009828948256317744657324533000801195032167356329654850159133420383240743002988846416539269878064817943449044499551980672198012516114293481472282763702315136512600955012895678928570342495891873315070966421252022804267428519418535239802321559424865644490924990572157186837526084526695307783694152993917175083159286637986573945901135415527925976277770646962169853789574760273164932637734530067434234239986120468407540391509551645202854076122331262257902151226607832718148768643551361066919897158318797278143813740609154500426521536203336932362565053320336441666709195252349512133392584118453984606316994121361320444863773803242688956717246512344181130851455509205860753606432949758626254015578312309595591886327342157808502566694502739437928192649697851765636183142587355078386864449055796805772621490000963537638109668154367837859295882149027469720161453444006449790551012791601179850170630686175280443513788583746014165892145816644767943149321624002270698994176117202321187828156259347248455442335329768389838113909230136464453551436732180391979438367449375218390500503683428946904045110616410922676210881975149112833381928276844501334159125541551964006515596570883783687777998964870561551575297952575211073008680785569810709999891600963486554807698017997347015439744031087236674677718458818864560183867756431413232289346316987392922573328129389521697023831428406439273610188966962048833740193648495507196010813574979408930548740177138262602648361546223293832805165533945521295659041247624884139951671448440200138686035234497951801803566690598313689976564359250858333919614258457655223801871125151901126471015996685044877354991152160786516263881552148278686506273260095728708637879091285476746573410874652449411417685350237523489614182825699204883704543355135947835394961762808599635163810734155486214013877353344040737587007171580298141108071836796061665225385894601425164007061254136123669295769321907549506195836674776339609517900657500911305880734204652895342570700525006033409423777468850002894844881873064350070010464518194711008479337683675813054071208193681280473533648659867140707256055737106812994559216890543227734882975926212787398022364675530023688924794742519122495496251902594645953582296155283996884509250993757987461671689131611493510209280466743971517578347340511414605075091049190133694992134595280168576251740237208374411883880473477640961486285788225680411985004101982615326612758908286560561719486776128498391945938072296804780001592933301420884949972434093174124515984059344887183732747450609325010895420027414357153409637256027036963373014851721515288242935780027178498135674662327449529709867725248493438012335734505363052238837198158498020046776024564951098851789689027506529087526597515182693615849370055999999858721855137721040162171242151588950283705607843254534648342650879291990871524550825198133657237383440289045250778416829533506270998257946305994922611695285687426684562245907859222480948933939068053305423460330204033124451938493277232184397006729474560304294625263073367656944133139602641213469456937116426698314371350395261783539577385958937828106851373943196648925486810322245979882213899937280040524593121657883348)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [13470597561009150779875443102776468853170017808,110356576607101797108096338201424233487612941473312,2285680699210221848015895362897949334264384638797571344094710480926605125482110737767056119330,110356576607101798487359663146507944383646524544547,568963797548903444862428815940454273330009148657589928688431766069262633342914011708668439539423618635316,38944762046103104012139907586725429,2880193821469335973430541766318724724397710,568963797548903444862428830778125289633664212138204715716946650431477187149472582734734566788442374641311,37484091789007808107531414598555296,40891873363221060489695665292318369,307072032922867508349105476205824906915,69452820882447731103607361682362585874871134603116589390052502301170916589026652871538691335923013285,25962752021863695313050305719441062,38944762046106646003185838929745575,40891873368057206742228927343400616,24015403015424558907461287151802030,348927703855761219698350316338267920048,26286993318060046824709804441835185,337644439194149425165919412031439378098,265862475865002155865607695309296113332,82525731952869260406535588264820756813859239466019221958343262910963271497636247250597559000352862123110592255669,24015403003335005581424214561461943,116933333969600480352114218839570596634801348810426,8141586134879372922817173994998779313848241154857617168063,3288099320875715681430851163842,43486476661956663344217073532376771,337644682622694467902191211262225815237,25962752021863400093087530986477254,24014927625896553688260121381279431,265862476172013705378482625205320029899,27748545081548683731161803732522702,227315350190570389639691804869464364751,180786690887019922300633359198328100561,303082807254493345407687254275701085906,24014927634359181999515117696554708,40891873368057206490011954241607382,269408099156990343750078204944663368059641247310124759,1034926186941958572885951523666503780458912659929081822187086016201862690641515269849339762393,353595011675925481313622101479824365274,341258444614200906683808091031364788934652587824748252,2931567749430452586125570873054,24015403004543931401038843735185119,24528077284116666372149051846496052832037906693029095149164478322430880061508368307936,36348613616830967308897256181634787,36348613616830967416983647238526693,24015571422418008684149211246237414,18323798718695330988914440567154007323913361287848969694042169305939733166533518385543024191051495,5467043063247482092334091998952,2901980534962489597410538748409165874566889,26449272401930183902095359579625195,337644682622678750243096641806947718892,212690516020836418285482280756957943533,2700651025271695116664775025046064295483119,36348613611995264138558121526695664,2931567749430542671314674816753,286540952280926410815313651,2765985240045063563448456260643141984327412,2931567750906282192812317611765,13471261792859106092296916727057369904702592758,36348613611995263976402144514283256,22068687851214777970012093631698681,1742442458415276322546730454003616658527998,25962128096456822748526503732975359,200727545178486508242608070025156171526,329669314529127008725411999445253887751,25962742118343085792008941171906317,200732819238771281090624943554426345248,329669314647975300667699457731209991980,329669071219445975590522201567422584621,329669071219445975590828439737497818927,862311080207371770828475226045567417779263266879826537581291837366,126333884523110779373384508476578300455931907355443663010386465311574846169990872623585276,110356576607101798487468609130603525259917163534333,497001838928660052720118960401816039599178247194178069856802052095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 109410434854200509799318936190754144824634847865537640988017242729618136955105075681546652436073323368331359811520449715471344791322931147001910249549576190138258866088410675200221797206864152439275933666725023852491304503978006545043840610686947538789638401396799195955349353536601096821766235031187274673410726743070099436268910045844163825967076615947792134218996215178664850589610195729933189836615795644644151972501091693036600064168907500662825570992691352546823072047582960179231773958378070972600994774954724654239012537968483592350519114659364452075768778548606330713531290845455742394173518314079994667782810607870655089930449600247621480597449861427549700736891629779993169259213824109799462805507310103422340205421275560968767457513697653259606532767025849463184331615866808246271543485031546787136224511755380562343280930994150441800660377420763638901806910570337370080371090375564811033280660267779291407279184099515654224249893073494772282708707906898128462518993590978209698835768619659645977929991130077119311302024638323109090832689265083913341559210797851580160323192956441325902908350323766641504698045048106333099638447856376122555795206158630004011581929457463605263751288680384478888559776277845000329709107276226571428205339028087325403991275240786506410211493353401551909072362177035680553909438760091422933892520326714550548982839199892373129413470012883788255835618559574307161357896376771674010137023006307692252206349486486129385731162423911668345342259292731547022686490131446745028954017088522753204713327853972437996994372831515638393365982182044325157660612240882174716201795739816428942671399730849965181629939558333481735528200514187200546958187483112374403075497523281991663969409063332714020004890298780701360980405622010930125777609454141100910049760718699954779291138231084687757606588305405379443929278841769916744233158928294362995615540496463558505848790742054831255452490849035857785362666902288309591894633812395876938708559714569305850646106628500513806686375300616026363087363983182720692704163690437632196879201804696189456559417942126631236050760755960521715002554906962610902486165233192156974328850953468103669536669650093272130604088465918998570469529314475807877616232986515193906315756614142273810750347123152411294965646202529628186318909456038611177689563129899909637488493106070145097801957628904304051255918230127877011645235251119920684084455773251236720520189826389645916891844304831391622186824431938429284958549006919557766401216022773598235542790500322232034584573042239074882976130739275223695332067118341975185247805510022601843623628972664025212601311775880439847853589212082193902263660329579427449398192905856173171918732682107076366892726544347395383168137840704333249151760808166484733349219669110632222882203534581444508895812514905514799099466070365821738393982529577150638825281299764093924616948073261720993444771497944493784253600141089730176352043700559654793050316911116666834824444904532010549355480511703698793755228246756994000793287441585844974242049255918530053499684099145579235831938905592005439948888932483376)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11330096293040006539402480719477573655202961427,26449272401930183902095358774319139,38944762012252443247225932884711477,1034939117892732813243817368548172643624371503115155568175768282089577812036650788152426993778,5476929649892202222477537253491,156864157617870762744337563727712852084,2814859607507293618933214021940750292457589,1030085803425866628615685380216,1768273562799984725336670329115563320395897261658167278936116358219640518751349381700174059641,138253991962742876746046859520825104507,4660893189867873036448180332313020360980492758848165987370857654021571811081961305254261920055239022628411516,196739779833637423912077283177338771581,1742442458415038590909604812374814252603519,2765985240045132897769147393483157471631492,25962128096455789640779783964760198,303083537579696609788990885333387450503,329669314647975300667573350337057659018,36348583901434321181318742463748236,25962752096817538851017280993007758,212686865177196978851373818865549482127,200727545634048443732645679314963470481,993845963730354090201080174089524756296421469681981587,25962752096817538850997489246410901,206045106109543777319787973784808134807,42090544034732784305106650596962344783781367223638403182173985659021754313623105816641836318450165396996033190042,24015403000916416018380011912566939,3169205089899388377286107469981,24014917728420868575359661779753118,4437086614293784194079521806495,2955855452891219284331233362420004831600162777672591408931316236457354743909519903870797825154603294042521925809105730249267240605862,1644360053833817841928238240636792017688743,42090544034732784305106650596962344783781367223638403182173988652177107567312282297788373721397825681142900168874,3723877189608053087101741963436,24016086405474498940258565040117934,8478221253777267206093351883146630296570851353522643373119046178494501018300470097530014562097327,24015403015424706445376282910922930,30505942512518736790966123571714227,42090544034732784305106650596962344783781367223638403182173988652177107616312943134403506414756765286426248059060,4437078158896686718790319642807,2700651024622568841397317967286723029670072,24014927634359181999515119844038842,344805736732530969027433681690315528468736960296045813680521875000558677303596028122670731219538285374710670461868220,25962752021862366931282223063636159,24015571422416532836517127920326850,24014917718748576448615305640974531,196739779833647096794409754901029820613,24015571421209230582608956893567175,30506011848043778176200975827376328,24014927625896258540359344638302410,180786690570086717552731123186665789643,206045106139284562441307294615890335949,25962742186043669632272908510730446,353584951561122601090581810463697344720,25962752089563983933305310782462161,206045106198746787804854419809362548947,25963197680277837977869680838187221,42090544034732784305106650596962344783781367223638403182173988652177107561867764427053358305983795933437589821656,231768049894885869958944420047995488812057833931370985722078090102589488315087105644665049,350936555684355638941192705867319154907,40891873368057206742228926537701596,13470597561009150779882697690729843553583012061,24015403004542750683297541253535967,487093656700585582887724140701718902263125542491391062947515177184,24014927634358739277657348667316449,24014927634359919941346655232825570,180789044280397931634582743388680100068,24502874167286566609022247913330918,24014897915335315691232747059419368,24014917721167018437698118224189673,206045106109574001941288112178397485290,25962752096817538760938691644266732,303082807254493345260005092149665470701,212690516010925636152086164764332398830,351586159847331051444157930458828609775,38182550829012299155496851495544462527755637819937023560141099278652503096731094313215469375517091824699606931696,212686864563100137711684613937781184753,359053624936848659371366645,455767690506018993347860729,2703702151933648721566110947578,24015403004542750683273349849848059,2693930422095688636439908980990,25962752021862366931282220647487744,196739779833645886687998519554443843843,2931567749135250637747737106693,10074067314483781539354205262143113495246112017182740462838648402505799707500999960704098327121728644225014022,206045106109574001498440136028421134599,163706025371166080703984609698564168187927975172362,38944762046103104012124512275962123,238233251842223157278314806235423355691161884508183629421672988544278299266274354561915148,28315135193648142646317009315633421,329669314608361220001169399044191557904,22068687851210498055109441380161809,206045106109543777467506034965490145554,30506001937269170889537466087020819,303082807254490927555939795688977864980,38944762012252443247195142530570518,2700651025271695116663889076865795320355095,2986071227274720587758683976310172795222191059919085732509319254921192251419959216397401021618427708804672895026680928538,26449272401929003310474641363015963,40242836246231619959596413208762653,329669071140206928168818579449109289246,36348613544294975410161736666749216,8478115317460827887722909377205311145143891824958957435935427027063534810529886625740363789343009,2901971893439053865579837921443282954590499,112497825749077833014131803464053098886557636612058702289574181,24014927624687332720740317417150762,24015571418791378817263514471897387,110356576607101798486824804139141376371162039458094,38944732301690467236285229141334319,8478115317461131518672881297785040496522576428999177010804586063623570222055199589417402675337521,904041075565377933208449875214025093337189220350171443,40891804034950016888066559675472180,116933333969600480352173641170382078465030152788277,303082807343626238195071916825347627319,40242836246230291289558373325347128,329668097535028352350492895297073060153,27748455833809861944499745350949179,329669314529127012267511116365095770429,14274088619335996136739944808491782799710492993,329669071140206931710737561194981759301,40242806545342525758679089252145480,40242766921589419978316412020595018,265862475835275876673440246468148992332,11062503686205093260427672151650747025093368141,212690516010925636151978058582066207054,354244615838900884223001227105633671503,10294117755913032754580833116599422224857139180696189760150093680396450446607853140162038263002640223679125844,4753995645838190659735691204949,216672439516622949071969156922716821847,25962762000337853134059480454011224,110356576607101794592691302802657426512433333410138,212690516010925636151978054180261370204,30506011848043777960030401059363165,25962128094038380849515685307488606,346270789683889104256390365249716525408,42269383506330724808859309045881190,24096928833340609729432552940509546,2249014051636327079351969676464724949518421441464827415764812621771423267862940040021655263596,365738052524365536108956921743516823302685571783480567410716845933587475299279140421736554564502314095177179076860279,10128663332319808671476712543820917284945475548024350359449127951946171587575934874855174709404214649161881978,30506011848043777960023795399170427,180786690887054981149402183444394678698,42269383506330724898931301593291195,679729252646174043177973946880335092499760980295922248546746901364703736540946666499778487540201252079304107855288789,205445146391973344619601906903947350494267395234546506027205352306597565892711200293808977175932527487489026252051566579428774151770232429055]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 186027453697672268549587672353690139753261994991490472954103933828695796769447840204495804756086498428917803395486124811166373718528924086296108975586012934839115689116737399291202070162780084687432645564254064200310196010894755178287214624503937137958659721369988833892627267179437878355404021406885732904105042636054619146784789382914467833605143799236610209070987254908002214712655271928744112886521734843889392650940252184480089754439353344896969409378217109051924506852844708236819457977174782992333213626762213615094580506954299226429491351349021131834035091645475214174889659801575706461524567355293697129623560233068779419327926481897945179325618593616412274545403467775517263705608578126755320663545720065330998355340431612673210736882753165977944396065073620903652618989176829978324620316645448710282782519479945051540480089323703674146840218574993795247158727590370433011866166810448391242903113657294647855457079691576128541021059590949424864420292137882101790157938609401893253750350844641210787652663787547273913219620985601561841407997672299211419135636387997049148106078561983723108699871254722489498271262999059754216376339316761852166916606543378190360556329838476872999559842448668966002484135703375544669289307374675142154865508853156096800610687467001386494971635312575461681016683281211347840850775230864312361311111483369464136636534324556205798972868946060424084664491795766369723715871964015154998222031447902776612709040986783878763721096155973547412996766676134288031914608085907633102924616755763186896337124319728488661600768263549105235716666561309380182642176262479301139780883411012400873341042642331547005321854483950072362452992445832178044301327495394433167434090523191146001211426517183755640637019894107921913286313168408307382187472121671439961758786090489233175583238768579297062744298388887489568787202747796125453236681269495825144159119066744087047612711958633447382866073475201260811600971528253958689641056577575196066241111004932094493018580672371128880855319642637881317390528278412341647984352353098915241789656239456105393044242030992091248720173621838602694494070262429331800895903318732368344180975257575044104300196893565617611958998945217066225826954338085390411718484347867918175647650146435664034039541772579879257016940140533650881770576680402310217931858996070031414885085807608352126232486409429242731602723273028405906349157369154023486372387645141526119742782888586216174480299989113399176110719428148138386536306164951760695634692382465236535252348950781222582373861664560988816504627985572769407003066075879501502737944002413139814685936499031412473136334665675289216884385073826813964946887365640558910892165073487181671161372707673153904159514104202685565031962513049114134587820080149479448841518924924475754375196462184315506632178429213158853931203468437044357137430757699402612736296284740787194265502957147786139281987832511969135225146936551522010412956562917749566154303211266651060528812022914518651488525953198754293969993400247446831966093952658695534734282648107417738867617745036296005791637061545558720765014819383051841370650003581936194859483141164430840366688658891925876445126352105611054784507563108980881936899699746442057920947367500929131518838704537974011319111001051635885209291625221870919658564649023653445725595469759235821236375777022970274178140939331261912439263139148637564798627351061003374388)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [679729252646174043178708200587991822125026240971933813720312980872488494318517317068072422156122990052860003023428123,82974762285909917380123772812540904846162229040029571355804065104707326066316109302008192058701141719082510424646,136649415239,33573947999607879489991490269768429661204406213057738823170219117839000525662073232283,36673023200336669877675822262918044,5449921675937105244202289167206343034115952196446963456889662417445627067222211322633843764032978370311592886,359057019408000589192338361,10129093363310306809887626492462851578316632350166802251918167057946034230192071101970087394014687274272398270,200727545178482882498184913062997466047,2249014051636327079352521816175761614167653933181074677239605025973531766857378752277873007565,303084186616802718602122595749840821198,44645758364790714857050405486269143469566109836850655201503521229204150981196446259828119355386003659292479167445,18323973918213187550435989812868689316529769762535213483528183682460359893728169847919605752896473,44645758369276766894803676302552547091985165097579722405511971257898265038884312363240048523878264942010235460570,10129227748541683542282587918330367808326403585510859632608435867047880102117626412310483651347756057014410212,359054658098656165780102120,4078145727967794109777955291807935201668582547895858654565208136912805436005534388724641198186026761100621521201364890805324712612574616658278982050138789354495]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 139580800978532072249261350838866146353468198125847130205331226638003262835161744083616274163833065199603014993133333857334099945189522057406844828724760762254638789358891540162280801056221804993981403886191643842234018308266524202041379027222302610287329005673730415225498052044792970503094833774241185378828469196595772631072192727876176471589639132829788608994269429189498845203764689523546804725302075016212720169064431321101632445927313574496234155281683465048128251135138007498330732055690338384853954218313215776212841746242007053770478097654826271224457458168399223240987691339708059260045374436632816109529623606390203876949626852264549819911004334012918844846519995938011342383211379448648737459110062117435721398071412689641429621111047137878996827263210846743432220976612178834638537846653402448513227390204990680525226496238684760111283114558312889228361005150633364113050213964907931935584828763569872106483049184706156391463163433197861573896219998350675771233986739094839293190782529969423918689142269707620521334415715990663328919644294220624694722063772272139382506247607774607505266736790730220101154831018147168873982207207723901958329321736308891126289224027843276741742059291374281077464361552124287411817628546735146152330461665846628673466176556411968655859931811890045901039346971911257175978501956104598811116853710317249092506259090320271494919710614233321559723473932130806573862018843088742989158870584833446148156238951016556375060872826870699243498658782690242848419670047027586799752064365118102224639478865912742690811528910447495589123792323875688556951539505980860404958333963019260503734825705811657100915290113012497482342303662039991088417737259166553079076540381973032467015075286740065164580059672451716054978580256020123870187950115272417257350963412307449952726263631781911787866630229674935277285917584171366934736934141504554932753447857463332713805342410359801475885388657791233560791367060696403760854927131922539559574739308962354682416413740360909996939788902674385827062749409889183058713568137112839772294123604777034078440048504474853191339105221534477952630011344083235019050365351746066381927458487969094642905575685386690305774813795491043817485636825603875699924382123585772352762679594049670625094424351519326492015425211120917694267276531520668635838366858848648700528573233032436858488701161636820678388990359162526426281753974864596806743927970768426084227600401866923487681436285319681561664878476169448260050197991006631214174666320403623469234233239334892686586079567281404885828050837153289476703088494399522262779371878976544585365417289800968398314374843089153809490168032796235486953067932471248401686282718625939955958754604299476099033124848901048371091138153404839668870116163752919511626833344302998396402121121623412324121971579626512767414053903009364)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [133427141662,367551906770712188408509281501363379232,2253088123588818184923119548464292557737921419623991383736501242827467057801031834242358811681,665273642082166178446395106829463916428592858049691167566591822461578368295448674282138527469855752428629,129132174422,19148456740462739592814643741039703,21905774882800077508576728058010712,32291636405231357677767748917238873,25963197755239945819331059543710812,24016086405474351366305971874012253,3169281252668745956693143198814,2931508511770089520916028693599,25963197755239945819309065552829536,197402041002726274903511473691285363809,42090544034732784305106650596962344783781367223638403182173988652177107567312282297788373721397789652345881205859,42090544034732784305106650596962344783781367223638403182173988652177107567312282297788367676030821816251625610340,42090544034732784305106650596962344783781367223638403182173955725640631057219368988262712063872755045081530080357,42090544034732784305106650596962344783781367223638403182173985661944980682854500452120551808021940897428248042598,25962752096817538851015081432751207,3723877189607836879129082043496,5149973232908904978650550705257,5467009204911340248280034843754,5159816296010221388152397012075,4991680133381109799695511460973,1666138785144305195157209197622216601214062,2931588308253061875310080957552,2931508511032147689380639906929,40242766921589124632237455900679282,265863855375866753692341680591165987956,19472262163277692097322184831278197,15577564092362419610404890259659894,19472222495993072064118043697126519,1742442458415038590910637794005344580050041,41657524977319446616675792362226858838780171885690,364510647860683665497886227576925390041771369619029020081704010610497101003412990282885866896780726172430025640483963,14274088619335996136739946431877354068587584636,13471261792859105785240637401434445707944926333,32886730854124797821054468377034102546341315058816,110356576607101798487359603907814437536325272083585,1256566253082436949368686690827554090933094233998855390913867473195749213993327456001317920812871167614082,13731926382360396385415947527518626607452636124319827106947,43829788191502278696069,55635704398676391730310,330041766593454182076882055,27422946905149825990960749471702152,26773830569670458164952863059582090,3169280052007283877461758483595,3169281252668782003083959245964,4753995642296199598409037421709,993845969037969559076463646693601009167681156938833038,3114399134420688803989714058994491590768832532048722893967,4753999269073820613670762749073,311059148824479106846003789539679280274,344805736732530969027433681690315528468736960296045798868369290542653281753949508233796009164147070126196625466563733,11419359170177820790388746603412444163606060204,5449921675389491559698535825960588802437269267193683496277284210173106839059419423232337338602298391016873264,665273642082166178446395106822226910851260595835717981003548828220748994253846139029672428469361181826481,206045106198705684326987515821158079922,43242939167307185580800907216592308,108524213413721982187621044777635611778373124201916,2204199260156790518853560423771020397856996293001651652532324584830315192204685405075045195208,44645758364796729863468360619416058283663624160882850875713254559925253119770781848708613921657075938353978908111,3169280043742926342063968493009,24989711405600417246976269611572692,206045106109547404097246817672332254677,309405621601275018423744031834766581426106224663329696858245243766698917600731,36348613582981044467807019990556124,388070205934956382462778847,63583038065827956744964787890786264568128191340007,337644439134734347909319231982154948072,43242770778445114142980012639428073,36348465030176330114072247071153642,25962752021863399894898354881601003,4753995644657599039016400854509,354244615769562942805932459465755434478,180786690887057399443330880924664700399,2177945404801116451703865372547618703941105,37159692092101738279995128829877746,36672854840491326939714692990803443,69452820890602340696685845453714290564043066304128161555430417591317798308184477895782190522248044020,36673023200336669751432079271697909,329668746621658110020739245842059763190,39593719901079664444592429204676088,264535763353474756201991309898597637625,2177945402042579981707936028535229224820219,679751948998392187650485346576271373491218308984919718929222626456247823427558293773568904302187535011241808481066492,279013757227825661935056150584065241817085732685046247693316240159850169876094236305235454,110356576960996128431265225284910650892574869691903]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31033928171336639300371364311715066257013451297582614920591299567019636245169217560498772993788262487981719191785258522165045618095954714109052420430975593728543092995994573472423907927437136306773488315141909306077020858254826737035340422567794464293618696490597383099388033659927940736932864568718388247957721142560577425748909428042881364950972635130325989760293558268547211215600501249630399532127756504773444274818525002987988373686188859666031591589247098842767794419073262331501258385173875392195277127943264737996273512966764629901846708429192947058290905325707913635798824537720941568941532057450211604256728525211487683616005958167477810539765265338542089227253715034612208182563213571814696687687194385290225015745901820577927129365925009383886458403570405079318945435853319679725068502634341127757431646398596741804908989844820037729212554381048858688075802106974677008151822458224513018067723884427192866574550277125478010491331107607664348590627521927597697423388794745856597294763727819186923382419285260513368410071437415140001184178278705633807947732232955930296109088909350708487030185028897045806925234324352891115567754820177211098046759922430890403769482785192659986845882891080895333147329725657543076237602153355158073879609790317468049109848680507745387946488091898563357388030587706793328641906448410800915056886292796841949956364602260549226871399701694926635152800512341997541558972202445442744996964617432845764107301782174857207693728236384305294680186262289186007770349566501304170756206730067398942787424994325951975390980328945937592597003056951507446855022558329352350617254322874413250580452715464739526074653394623320551983566467258096303529542221905142849358098193923812263609824600190256981302075481354074690082092764510540508962858749957446649127543523201097523898243978883518768752512747915651325334086048256487011028113524436690067946081860463019422854109533433434586341529712883017928105457149227441316120148102714016283700014065106293242704740022763801394727840604106016472284292715856736100593338540537976299253162790844805077923300345615678543791233046559268321177885866052013484573543623065582086086090460465850005152545452105553173445300516461124161383134325741174706454126983854090202935033125191627457642211094387195143703255357722699639357295979669698325256071595610845867913021629094079110139648745672148021222779522081656323150250555489898868374828672842592554278113975582664138575328100769534229080480636427988192883549894898810378349327770824484172532851587329962175955614982610966522805520909938979003365280658067545539829758592629477352871578078860486826875910052448263205359442333246412580522134724614949496645827446977930755422687057056874011485347034473692017189084920479869647138245562815605360333906034445990236601298985446933926782428834221107666016003812971020975416766401722956935290578262929822678260706320801565276327693048438727489937581859807399205008023395027646975420501254912102644234108894245216318173974066886028211892295088598060339719797971375459506965412553576818378118513487750012071172109963297627607545018175471388954415107010928731362685294932564328931733206460606287124178345677420)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36997413005813602061590875504647680,329669071140206931710737556789419056642,36997412991305459100454209546624516,212690516010925636151815924593944468997,24015403004543193477223899436588551,116933333969616434252208668891460359412122296524296,329668097535028352202810854116779630095,36997412993723310739679069849525777,329669071140206931710863664183571389971,25962742186043669650285107191520790,1595404420867097256681728889255074673556724579534216730,24528077284116666372149050842159775170169207486754772742169267103236735430877906050589,1317147670172590514522578870100547730389442325921799710,32454083870705731396463146419363360,204715715834702798374653448307358866977,1644360053834124854685791491456983064059427,329668746621656897552262067939249233445,265863855375867962913309200400767262246,25962742118342052648240021454495272,116933333969617100732574493059120497116948065426985,29207858395574822084110632958041642,4660955911744264918537110233965853574464557682602398251421079926585473710823103632464206598098108085329567277,38944762012252443301271327436414513,196739779833645886687998519554444140082,38944762012252443229207136328719923,30173958752148354106092735193123306984005138538855429136947476876929731061086444166709,4446972005443589870698123632184,30506001937269170889530869017255485,24989711411647997950219589423767104,25151990495518135063633940775214657,40288013329350044786244,13069553010992042246355860416995210182237063697913593568843,81210161378823094959616764308066928341758253009616171973451233758260189209310072545162952500324703821,42090544034732784305106650596962344783781367223638404990298080444404135413035959263638392842122538923554316066384,44715231907040337174097,4660953671999422604101463607393559725619135958057124292136863294092267570503398026141883086240565590208126553,1350361405726516244266996613598391375765082,4660953672000156857809120154804669922753278045121726158394619170485579284563965926672113548615942842502717021,25151990502771689855203334876339807,999833005276894003836501435679252957587954587209408097,30506011848043777960028189687062114,38182514108393149888356804687558843934445412767662221204025760404549230272032763501582455328729290411625762889316,42090544034732784305106650596962344783781367223638403182173985661944980682854499965322909442721840606472044650085,42090544034732784305106650596962344783781367223638403182173979672711047806244752854348761512554952915093356125800,11330145295695090796410666288185233365271649898,42269215117471162128203851665415787,303081509101040876746742897576557944428,20446451664059604868956127637315181,36348544258338844324355649970380398,37930559479656249564784,4753999269073784573876480515697,38944762041267400769710189517479538,180786690887019920234345788377034661492,48253119771931322695088647682937565143615158231973834522909917171245497164755897134969548072419925586757982199434,47371563053654512606861,350926495292236060458169623517155630735,1742442458415276322546730273846432054681238,253903155390880393487114028083395927705,19554471368832030211571950102781596,388068877769407265973051048,37930559327922571189931,304683694895006758135668398,38182514108393149888356804687558843934445412767662221203805042130529694247811707061054927653462086089687536082608,388071239078751689385287346,42090544034732784305106650596962344783781367223638403182173988655100333936544341060467339303605916765351227530933,25151990502771690035364911351897782,48253119771931322695210874318519535499826731931525299805302532802936704223473061265972435646175504235935725362876,253903155390880393487114028084201234111,2052652361666616801837239256099342342266562,492563259491919993603357564731378633159489809567631605302110345970698324369816607311476672398560091743054730623033030,406204989758220090248192918148915747763968957556675142163838861968060817972940,200723731917054684432660171225414704845,344805736732530969027433681690315528468736960296045798868369290542653281753949513550870291211647026765308965070937807,6848242816533027575343837897979105034150660520515766715980057996566224,353584464723875827563219733036420636370,10073614883858944654247643798291147696212008949084319189668506600996784702905622910388685535724527651337117400,1023778252741565632822899702773044171239086309555412700,8438462922218652144573797151907556,3169281252668854067275066941158,36348613582981044467807019185250025,4753999269073694484289868013290,4753961791635416667837070057195,4753999269073784573876213423852,25962128094038233131441308874841837,4575698425240308019120022462190,8478123475054603344276815506695503016659649444322377079241632988079437527141486353846951668195055,1377628530141741922458847816483072544087792,1481069051069654847481852208435033685630705,886037200932087470627067274175925021106451420717096690,153389435190727166670982262063910411490856229736188401480191615139087416004966035170499882822253256435,1236408551337506252139392806014765963926009131385213044604342079883043739924926271205074739672489587220212,13203522181380874157370691610346478247218814709,380175675588462988768275641928414807704264011692482294,110356576607101798487468609123372257463435822112503,110356576607101797107680383093341082296983585300216,107066489577462889866352630024235140246282740528980237018570489,957920064176400335405481564922562188691585974896369402,69453588510943372952316738626737195389508414288057494512591226294227601478062389477437128588044377851,435153012067549139104085664401087724727286453723085283173703257970039100382972,2060145019929749903983484870397,5278679097571677947133996211966,1617136797513395282441248437478981676146431,37769240918124391897429691020615221862999030679240787165776647452713131776,11196324490950294882225766679309226676273094402,329669071140206929201836254181430140675,910066066968730706679114304947423165629213724210617452757539233540,13731926382360396385415947527508707368446312877937839841029,2535573241235889011043306938119,406204989758220090248192918148184952322033042737441445629286632158767226134280,329669071140206931710287196826682007305,194748884720298308927348689736665649560902680289034,25962742186043669560208717403037451,19554471407518985271453898510114575,279013757435331421761995442694596856422784312275035570243629944917533881762217534219722513,66690969631197032296141588486259545276733544048763995127127830,8032388858218151860399957738626842,37159741609703309695206124794847003,227315350190570389196951915093632982814,121319088017330268441941222807873188454673724579616,1069699889406013868998261841699,180781498580257865092398186884493483812,1486409877147907927196495103754901710282534,38944762046103104174287089580908327,36348613582981044413735236354481962,8478115325916780145529599806815760518679067674594400928345474478526085292288484158094782754823979,4753995642296361760984998616876,36672904358092898354925688955772717,336186547877069676699747641668409112948875767330631482410760231886259711349070092052335017525085131613425986003115826,344805736732530969027433681690315528468736960296045798868369315038634865191422216583482357525690397630069084971441975,904041075565377933207963028057686032226135089380335416,1377623212093587260226386309649585661288251,30173958752145703781560861125553988554919219772381943120928064570487938119842492686140,30902459586729026926519215000057208329319292595543155941552877513966890478680395587390,24015393153007870083274670648598336,290172598959535249886322502,159525615653653568981336785769120407393,4660951429247210679720611653939088594888128459051019090009158370434518203212928017931383026472629875568123762,353595012795028115630153512276848648052,110356576607101796621070923332704526101786609885048,14318020388172696730525442357800960131483148157,3288099321908715335158465961855,337644439194155469795017474182196633472,1742442458415266419026415990804232861687682,40242806535669791162333526314459011,546329209269126762632302446688593689638892361587204096438724304775,394966293622475284827515205802977133859446647484849553504318267272,10073941888777985885395604349189030368217410315810543233358887298389848965606097436361757608749991891048701840,38182037011400897057713870039506195080690908351577728299226725968686277296205275974333592842223976741432836857750,110356576607101798487468601869817339775660774072215,27098339224645602340964829340573595,220665883638958728981813157163832844189,1306826525946359326549005199637655703035808,3288235946909166292905545310113,1481058415947535167675331137665250783141796,3307908780684068553995091124133,38944732330706457938608985564258217,159516446855584661340452117844467031978,760289800081319089916120112205655071759705444489092550627762249644,344805736732530969027433681690315528468736960296045813680521875003551832656800709991688377100445422148363497414696877,272548555347196378149957714660776342334886063563835826671962519758879088713614007239548847,159525615574431453457948257700445429680,4753999269073784576075235336113,4660951431708301625632230238288920663897149024561206459383224275457585227970683878806738625283131254975340494,4660951431708301625632230238311160887987123531461311055527248902691122884942896592611187724365230783227600852,301057950886381069587980245,22897538335347790072439901001444586966782588871733933729050866377655445800353264330704036222201848548739969906515023442173885187656622046,38483182623116241265279100768172383156700653035505677189260975453639761041162858342368470304679522716208160940015,1536612154324578346347728395464675521134638968955909712265491605410929943233936130162843875549659495229809843332352914322598260152930778147299327]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3261801692561364257696343432587700139358473154452551705245679229489609319010264238526824689239161194326158713888075273372498312090965834443262112195408937499376008948394176320465595122731723529142482297862422948270666614909241053112743083565842545268111351666608109918281334084856777321944617552630679619539809183279635398680647678364215677750112886672890007514089644312252917702017625973040570232221301591214627747572508830582515177445320353777957514457033384432631389935243658614386328720589837177454777395830164027418242144032423026228900676510990151657015696495707218832175420013460481830767099274085006462675794384423595530454571719265312577253910624831479006268689474916206249209467945820711148021308717299725359284881341705463988063340360196739878158901315299766746648801031964910233567098472081974154751238269611016881229932756930059491324773787416627171949212639792337114856190327780577014738972423360115891146126174603895050928567700522308175714959827938227058516306950185854860983622322201337133548862454876823439311644432354267752871770035691119498777792641060117888974930652710131386263756922173807557097763762153521841245382267873079116166924510063345178731545079840074381215926968771368825677344311577708619834931780046553353315579775559793638199988692013416601643597741016327399837513280885929045379761730068290881708467970440409599889935380688019438351454681304675462551294782469159222033008293419615569382426979094521827102350558277212930435138285733385786758912583385025163297333046769252810768275361044335826242495138791403338277596054042382439021021700799987316325810984391121872787082189134941659251069263236684662096665840797814134203550348904522307084546210768814723602292483865014304167384201285385557382032104698373468960331385554296253928425303170750005952465902475072154557867434426037965880752170419355497133917272317749890019614468026433694792759249043906038130607074074457264499704783635947392393573612021899855243576208593445722024448549954309373453589693237150434432086195692898541524625740656288148524341520707017206420450090759339126367682931050684245967237156334729387996641800313749607639167757105418035699671721979002431225977767479912669659428315376752502047864934225875689115048528753946796951771647802309635020182626761536422924074004024390188860957646763312371663299588752261350325983213556736490766735814174677639739725061421003045894279751619871249908409356050871325674109608802193619888367676945584740887385059751782190482619917333063651617502545764234270090895590390635412787896324802545575234517065987676696782621320106189133936530136436768561986743746768020814849931668932089210765190121266431228289350047568049296642825816053303747869841229923795461928604749483936314485612723546552881995032742844076858869000861035682476721060426335841231407304908661703516319555927411425709958641276992745669817834629366768514094670098013922148009908045302811082529231851073143574210113707773504516914874401990807235807975851309973540795673605206066255204458606537883516268442519112842806037996550972208234832359198976216973510302215148794125928531124341982818565110454237505080003871198319806624435250781643813700706365638831290562736803280909537833197741355739081342060698559316215639344104539712362507255138663273975253705908284361943109809166211355685403631863392080550711330718432549435117289637205621272127134928298885797543417274714254181174830525062664977020837375981826609989895336003677828822030872069789001325641539362798457785619607081596734270306271374051910649237621044873558967533522845978153745576786909277399666683877260772430910831762120650507856033223157529402882314358079932343005321542903596106632878661367391454)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [24015403004543045903271312713064571,196734181383506071096749467152341540988,69453588600580418491843793366684327471770955633972599969639493355130784523297509738368320345760440445,69453588563907305594095758672761431660226088013324512678881588207278398787824225333935214151218602185,8478221253777267206093351883146630296570851353519354414495893766877821436204243148456093412335973,69453588563907305594095758672982530187781310153032921612566242962935747041458895093373044392649138671,159517177289762926694671854474783498736,568963797515528647426832455047261648160570467500597086659355815624842085519351071199731640746919908712959]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21829604330905548017378029712913230843909850588279964289328734029850171185014991651486724673002619332918809543181519534505550003543168187189617427740131174331022713105171734101285292225542594262353517550774499552600348087034579222908111415295830770905502498807926591731995287387477158369957438013844071987329077721960378480722344645827415623123252031492249901093644089673598030471629990571565794010099092750541467296956608523199624727677423839533881074972493426761353339324266271963728961678445758587941610902848702157763882889656908538471719443835145882074205645197927010763970501329394624539143257173180479512749553519912724817221689809215519819974834603549916993018239199634803888377680256357095270171870739340090090450162967144988981968374748922123046399753965337296362118653194089865700225588123291958538550155714016111173989893024651598158557477088251632679475320121956244410011804919435148881999579305534935038551054605713768688949857651489868599125728199020372801442922386380736676181256361265246737105684384471724735807328070850833596669394679992904926146612663540184756909506659097674655048307030022092217435223426926136856648369956715905539390839278487430874696246844280092236844191341182258351855728979119700028435309081005923984937852092263632144346418901567398098617136239019286649587765016597238394577124550767655444008263503776637814017630131574774965341629848762130834564136933974398144041193669526990994069190388873163305406131093261397239036869377986973541460483451057030998228514409522957423817364993504358258158185341610294574219904855132922527762855830471456127589933730351303047023013205798685358967789172144420652728321527358527778138158732166820366147486335069717886364904424521022598614296851431469610921176026979099184382812906793931332123491671315064811586627764251193966383232416423883162075012313889013720726431451167463351933708575522463909341933813087794013806199562057336410124321870731655551464976020754962732547543911859787063857484188120896017182215928733030097726929162110547855268155891453509192451680690971023329572373921371792920450314223190584108359822782577315084257596392788160748034056572199039199441685998485771538316101841752540677265436969704663667398271282671592021794843426972673398448018715447225351835129954672007880316194144374391667665424123402519027275538053329166875230418543242825990750981123893905200250281523285115699564477847402004010683694154882512564370356074996602390578840953706530801105556335340509131516131605856368256172636368103279346321620369494051059914379287258489204682263274182451998258185501806080814699537773142068460071358124980915056468946104608448167097557554219378309119839563187903369484980095579425414726602647546327796443484249542573407281991075947577494451901946802656802142316796027205456494716)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [25513157709174282682218376104739414928141933905928956340707918,196739780002063761798353350045605306964,24015571418791378817272311907099252,8478221260242591014904267416108573200710849093464155883612871734705262684495342600906126359896733,180786690560200124561358153000472158878,5538277075636438030799021146472148046937309047014435904371834997758372969469279003765547350168710621031842849658715087523,4575714142751846661379248824996,36348613544294680118145767288316581,22068687851214777970012095779480231,30506001937267399984085400833794730,568956688216293095269553263221804243283751557476582762130231558011002182027239022406949141580252652348075,4991683760158820860556136325806,28502225811452361162832354720013255841776448676528,26936753373896624423361113792881330,167499604147192101635728553459038298806,167499604147192101635512206946302468791,167497494291273672745756771047676453561,25151990491888110851714699422802619,99641929674783635405588671322531267587457445326584310501122751,14274088619337862504664399796668290998189957829,200727544703059504717698561060331889350,10294117755913032795328515411484370062502411272669188351746626945964221970421840235033898849271227928696431329,40242836246230291163457577316524772,11415052637767449784406632270832108671349748464649879096635296337697279780548246355894816508846826,8478225339784977548900403831767181070850873618867089365504740259190208893743988915980860626412537,80354307854042874266981993063781864525101231337775779966919676,7847281189482473235937311454932002321760652732028538004479]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 562960871583299074569876166024434350349465198441797367354882281747500596938313641366138214737949407152410095325191687838184571488949758376179968812471235573434232769854581868641893036229828719159251874014685713953316656226014799795482807078330238891803304410551310213027432671450072461617498287861850981998028240917780023833390341801316230703906387221021712714185402794847734081672873104356947528452424720030794650819503453365778457148516851208879378550347531713783197655158774043933619776762245904305975838245891529908313241900327856106566989535103639051438171499427586291877276158061657935420366421628374764670979062867120409547574366836170894828743007455299734974424391070697146480663521475081961636200174151164974646665501258354705434318801171782268077315828598615708158798346139855269496427672001559571852406124732889160546474781869156458186986521658823428832869419649347261433226285987595500904197134452513265544094139461441085546346375595735818660564802471553835548471981865821472569329087401838759378442320065593844880783511002207367601548064418670232644349684368897241536077325377170310380373496642874821875695149121556545237529323073303289913392066858834972362730592661282563444292406711616935912621715758702644564529082008462974584815486741311231316923607574546395370126584598821839279867252638801729347208288279518298980580540276794159157543445068331297941226390376413785287080322869150808755408556040469429414064312722516072775235801656848220420259414999224446447259723546674080672086401840460138626597817200968471845090214323114704432127754417824314709189786269355743396165252137263551055636665634831176362447982505535466891799391682452361743285660482739607802823697654034480632702177713597431449017625287441331953951977729913170324207563883194236989603898361102377673442260961052936736863910781018739681493764232347393299790343982107238918118186589170514082793822570338224781545531884172496909411561788784571232242804752169496995533580877906654088943247804734943865209609306977205199946175194973477508251297191657498304330182607726553076571184929444933815127240810150471340983249392299159746715517113626738276809184468039655684830636238347446860546921760043384439555683808506685995198038028303908669210041526649558664689694094842977866022386977869065094887563231592449373976236916796710132910656819973484573310546812325843497270174388077728901948432957405209238951229931218121249481572516939093768490520558750836995116937938077422521854981618271315073520877898848847433390911661652560534508263772546445240950429377225610734404033939583001471447074802807147300693328616197527553789734135521152682732279539967347251127556977093653907659853166142384700652105396017076278094761583473028257099613254942645556783400022156505244831702067177025353092684746630952320942921702973593160941816657032067131890135306598286342705231167832227671650885529183805442569306916)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [116933601937926906882782451130246118097861403419649,24015016766041863045010915011601411,42188501488573532540896981462230020,265862394982954168886102676221156926618,1034939616672985752487077775872339415278376921231995382391417798433194176877289401895966844175,1383005125890874026729080467310815207747940216016905490,200727544703063131495139386151300015380,354245508532341465924518042068999906581,36348613544294680118145767019422998,10128663332318874034540560081844708998913091627789557673492881201833102014802395713691418949817405804625634588,75760039471628701704136921485489838148373866903972758052906716505795914782974556592722849956361409016785610581284,1256566253082436952850677898407311678868678594486891933132421005331261917257863622298486031034954991904037,3268310416200443119517873317159,206045106109543777467506041562559915314,197402040834368852134777561208724890935,13247867792732644139793080597015071192726480187,2177973983284185192088931761632634967270798,200727545178449031542200016520740283791,12132972043740226352335666283631421527484016039,18457473107957819345770138944148986632277028719268916147163108797518836306814590241887592135108008,665273642015318793910394782797814670919148994521340244471568508594514284424274496122418023987579019437506,665273642015318793909180555451909029639199057786902046372720802191780596148407515373466031342508035909063,665273642015318793909180555451909029558314277053467708496296654457755570868977167572635194577931605222896,816229924284019507978828631984385966717682987510265514034309867007]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 218656413371449662853657909937883034099931937550390289873753103409413029132435716227201282217368094648185528608438271416781192126391223403809331091594754718568872860172296151670414906406596776487467255089803863228985878894562109901659214743207358293324154799494018876052988809925378804867238857058629890193127065308225766098070087964166412916706919985117327129708413780709558662072688940274451236685995497746436089013909892294259581084244470362394736523396607835218887691482079663929822542416580089073925357695971761674340584505438919037401293666167978265405052556065720133608757238926842540280021512999270158333958207213968272811795689915617400077934779148217543192034947590687707680967595613703726013874899725207802939708721295462232333493635678749830463077063218870425682805703285544698451810257696463710380144540080661013672596415147707343246746364104419817398057718009480505922438238915559681639066583931542808960791478646335129327491873210898782541807628745504791914755355269167719551092691275045488561769471498077237651534305608694872064085040601786766786461288292120143074604827712198031680238056328417169064170903437197782575418595357182013256091325897651651428745783611770280684412203209423655759184002618022621412767188777708248431159446331252284016587690648769365628584222857305433682290032179494447254944762938226820555887847618389013051493844483525254761625085203509363918101046953193800808182098564921103562928750267867944036228877415353547136728459178943052430899773500942039496280849977425749154978909397113106015998879968514419060901580192770909744184354159137205190885022025990539543321519924722314313414519366197938436450302164007381471717667514456548123958875935601074098623764041168654882470497115839941881073087601922202442113264856390500730337982141970808526781722977513467461748596977100307198263346646465815370712436898513880254731681162013798693771286480571148033175966066862736176627101613445763885926867011393607980311245153076850149335543070611959426719535043818864421545090925155541795215334299735838317791922208973896499229776443902251697915726066685308034268670426688596289678618288888827494940706054176519676270361255389026899040810740742927927712646487645415162940104356218723989499785705708435982010646978628323985667729601666137726647296769948882716528327088163810178705018104739975523375422904023325328408844171300096780219231162055053895713031941458988516858715502267391255488530334908755665622014815253900313376780566691841657694434557447312293065620035282591461347764143020983734767993681448291309117960985318117761583303739543253360340457149498944197017506009848178177500775304873243996816447059278897185378634259572469529661706850161731536342654047033893408766925928927125043503472097292018626127367720303332853664740008317235495423874754742828615494891566459094180337802891714618722619536344352605501856928333058550399439696441566186365780560)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [30506001937267399659755852475967132,9913349777688366083937593299324576213593536744337911617809369023648616434866763517610908243306275,43242859928264339102089824987948836,168166895938199379711508146237491521322,303083537579707492335030861186820482859,303084186705946492017031807291598579500,58865116148506452580116102367663183244723647937471542756644445079736526637,43833517618424455636783,9913349777688366083927641422561625954471800045564457317587872657366699157380067142914156949251912,9913349777688366083927641422561625954471824574472942696182987440214616661886900076854521437988817,9913349777688366083927641422561625954471800045564456916103665729582216644465663853077042821179369,9913349777688366083927641422561625954471800045564456916103665729582077992762821703225266453719028,7538454642892509128229055088392199578414305845363959618232316297711390306709300308551407822358314300334218879792595723156561539926067232053720950732339823093759]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 649029568191861962679535244445884664160405117851098827543814723174776705767673507983096652119239445976429072077728204355611695169661234603965945831592753004702696112430253561378611162245180825177971285050414531989849381864226010551905045812470365507922060588024111898786305548903490984528679802896798935224482263509960720669871638548996464278586914592475496769165456519319809575161226168580538301157289090846241071687555360702619017610452190329840617588699898567218079304391660709079685974407671634156360771663721564892146396889916846375982095482461262796296520655400804612236851205050221214089404787081862744606488255041611843489099302574050279594369666435969319669346238201047824342691246523316447620878027842473230912888178995096408921739530869578879876946424203586673899040843991058687838153189257916062775109237688183968983489544031119042954259511827124175497902694644673792040976655732180504926978552456430678042148468895766092800735228391100721452315575801205101985809237391923410348547133200940655767463426949314768496604703083584914145009960902507976246872232945208313229260294420587963711709401423566350761924902190965397290740538338337750518841635360933373834335608354279526365834147049085983882446629868106759367806827411726551234558763789750691823308180773077375453205120956146949891220682259076632979425140481675344828376797980471063459076072201188321912111432343241042079219228734425071676868466447176389454257022853310218918434985404613175358566104455808508595562329102245149385033089808591069034967227593431117109513022424753071983532862682869484145067264333055480033290487447452032114866618109145861682322340904919628895699651480649689454384058307615875088495116470801001633089756898215207524910630512626835258429197877292323088181392504129206800288922971881840176258008968702655053783429441589430064424596236561711811397447590937986489947677687591395425549369805793692953520558731929092559026612712600686999281947016937292058507866111412475075543177014152037511187038881345163452320573188353117834982635771937031527663936009621921391433958924639640436565910925640836272002130949235217356756487500921770781914581707382911617424215743826042199689629851917976624206273825747312316606309369276379408227390254625093176982348216829232895337124751191037349998038951086836276517112481887586334030760842405962096313191336135639392755177402530455986890958934627295097567056088431621874583760855374441369921887655217206854273848014198603503495384949945407352978457295029166464712228487925327402400791410310792857211806137561505420873496822238379982914732435071472834976444007856959231173239832853485689661498080446149903855370091183447089188213527866968685578567985524928932613544222174086279272018297424294372887293668528578115740292760268799189462339961527817096299561046)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [70273907754914997984717948100211850317419425637378014132212290950371885825941340035653279471601035309,84329412656439564325579153794870981483918985011841724156979079998920125491930077409222696031246736792255268497457,204715716399240931513455381263373740083,2700646372324643035865387904038264422967348,4660951425692861327158302497425253209135947201311099221967010298078736508772821999618087523716102300771657781,4660951425692861327158302497425253209135947201311099099301515783445332611433104731724985610048773632542484534,568963797081648111225378722830231104630852929847546291744019811777189515149907922708873414426522170796088,568963797081648111225378722830231104630852929847546276770204563408858730842065414652157510746808086800441,69453588510943372952316738626737195389508414288030551363550361743580674285075026162053501647455365178,568963797081648111225378722830231104630852929847546291744019811777189515798964841902501596542898804992059,371894615992552173485875525842188216164914446071318404940365600619862747535912328427212818012789134983600237992585276,4660951425692861327158302497425253209135947201311099221967010298078731067578102403515253468576080873151113277,5871925420731664717834926870696172799543850710110695607342181545479968825120161192905267613667556543514650686,45397291991278341489975039775657741231068657967690234978071972731916839298817423147091504250630783838625055483968,45397291991278341489975039775657741231068657967690234978292658078304709385030434558898436516261175000174296148033,568963797081648111225378722830231104630852929847546291744019811777195497162686597194716138133711577262146,69453588510943372952316738626737195389508414288030553191408668429832623415857870192303664440723744835,568963797081648111225378722830231104630852929847766995048975184108992116792860975665076238372791906314308,4660951425692861327158302497425253209135947201311099099301515783445370723058199876830474328037871639268010053,4660951425692861327158302497425253209135947201311099221967010298078731064254951264602672109722383392480274502,4660951425692861327158302497425253209135947201311099099301515783400725675188620206374944337189209827319064647,568963797081648111225378722830231104630852929847546276770204563403412883743334614319542411618737824311368,5871925420731664717834926870696172799543837225200647223059971448642299758283846054533271425553538833608452169,4660951425692861327158302497425253209135947201311099221967010298078785514750570597896490036584855276347304010,568963797081648111225378722830231104630852929847546291744019811777188850535910030249313613015708302682187,4660951425692861327158302497425253209135947201312907223441204708220863415450042830611684625339447434316720204,4660951425692861327158302497425253209135947201311099221967010298078736508108045702828673159468963148284930125,4660951425692861327158302497425253209135947201312907223438211552867609731590717115561193273683806980887652430,568963797081648111225378722830231104630852929847546276770204563403408895897048362616824106564033911564367,4660951425692861327158302497425253209135947201311099099301515783445332611433104731724984281847171527630497872,4660951425692861327158302497425253209135947201311099099301515783400731121036043485439494993662645546805995601,568963797081648111225378722830231104630852929847546291744019811777188850535910030249313613015708571117650,568963797081648111225378722830231104630852929847546291744019811777187521307914245333440709208650706692179,45397291991278341489975039775657741231068657967690234978071939798072587014902360805252396032477751153294770808916,568963797081648111225378722830231104630852929847546276770204563408853413767783378032238100282941934512213,45397291991278341489975039775657741231068657967690234978071939797341613101660674244841013636957399405648979011670,45397291991278341489975039775657741231068657967690234978071972730088980992131169899846887853867144550841745254487,568963797081648111225378722830231104630852929847546291744019811777188850535910030249313613015710987036760,334955235183432349224363921665279625113809662557962500647342722164746671382608039200714977308702407980727932823906393,4660951425692861327158302497425253209135947201311099221967010298078736508772821999618086195514500195859671130,48102813046633797368503720924743047573863225017226818415347151220571904615384359843223033095913253730196077520987,5871925420731664717834926870696172799543837225200647223059971448642299758283196997614076174093972769968597084,4660951425692861327158302497425253209135947201311099197447081644224514775039269565213140585816276345834023006,568963797081648111225378722830231104630852929847766995048609808699659391144439692871503687164286449330271,4660951425692861327158302497425253209135947201312907223432225242161102353902368820378845314725050430852802656,568963797081648111225378722830231104630852929847546276770204563457859391678680553390883454216982709250145,568963797081648111225378722830231104630852929847546291744019811777189515149907922708578266521342817970274,48102813046633797368503720924743047573863114548843702051307286107277719619855949804454518063102197012897820944483,4660951425692861327158302497425253209135947201311099221967010298078720175219209794571839953533343471790827620,1236461592267718856693109676737132222954890067446353987015245159548889783200530935971147793405585955858535,8478221253777267287625459699209437149852637811152203992202567367006476326173295360519030364547176,45397291991278341489975039775657741231068657967690234978071954771156950700210794387532012363318778597495812499561,44045416305794837118104580830111059051669895019026130813973186382471992224325807410653540028042138240915115664289394180860059,8478221253777267495146594629212056135533762506410063847984868009959174690638684199700842391120028,8478221260740521350193210043284419843776531110587161968729298779114520190826980654522645239408797,220665883797433188340466011341791078698,568963797081648111225378722830231104630852929847766995048609808699659391144439692871503849313666928322861,28502225811452361162832354720013255848373518444846,70273907754918976570609226393349093375404600204098817781418669732111409537756485311629379738605300015,1595382863628683746732840535666752228087485845148379485,38944762046103104120243892710254942,8478221253777267206093351883146651688933639114110534192226956298819099652166359278519697274939745,21696115886713367581569410883856090192613504910596813965338982,980516218044207988565208050023,329669314529129430709013854405904574824,8578357880237797282440704732968606141966846417865003636592468018759729106253863173846556938971497,1383005125801671045934714585829428514612259402977552746,9321347339181299687691192171235089230290056540515761963215850043926768965761768867857814751814673517724674411,8238815992433885793522288105227564961033013872253511729440029726377043044066235463705446362063775865642265084,67492380610018392420534584158449252506731601490756232330126693932932942264537717514386890487373604503752060021247]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10993666794228113241237324807004766746216072153753847209449253764256699341569130626988155858072036520662553484916120918896745805187924987285533547562946853544379401874585047775419578876183231773958948124879012592479936573451543818815414480271970235349175660930162094478621072311593559847497187434608690209680313101514432485103995473524897931792637673228693716359515228669652036920918763101018560754778398277089028410211455245159026547243728735507790530036646446246905734387644460306350654264126373246845010695490591310426369049890226845600403943950531408097277143368652673917409006282149357802966899731048039414314142322993018978187428568055870259228721495710700285426564502566647827752639266788922083704693630832692078704946771765029642471749230834952103324835027398740384045315946228975598786790668325013960234615307088371392324042405505384665697679619463170568810631253050251675659493605709797394052191736720943342893909980595290874798544438850011977854677783304970563355176590861664123158561592685259320413622852517737957762886937039647080033584136556889303111273798448794690161105006346876438403062781286737269995058770034705447023275860852771163388337555753618286688960462586027806989085555989347725135930346343675788566175316291501163307858270796331429192559511513431016414462354428138201432447100418284545104147342239967931131970777468356704412129837398395823635357974017729698411201228891693695644415154706858425660550131995110632338701343217814245122785570755660757394352946342628301187243339795964910403569107448362034476413517763858135107352068335960690959367021882263286650096351239025375329387790388256015579014197841667741281211864718940710096079755252088070551381555553140880244625355357128491851778706054224082029893038059669628625885587007900808866108224336563735918362089945088524494094406409583880156009626288163047103918752984370384769489784994395280559597478983541341854180507187868227703392656213979508939907325411936575664071370310739901334914537974717448786673090131184462279295121723714130827248578316169868139007465565250337464078684476820674892112406100809845360651179636759583550549335259317927053121360945676600397532267324183999031972848726950406069824989994906134443424232797726873947958433121971971204836624772054816563513353031503898344469491331372653210206713996530375241490657296730103369406636841691092382344055025375985516372102305148397923648104019370463586490710081334539564381269267661798971053947959108263985422391701309093112344225714524549256656981926351299533339948810702786964357998495244335025351338441017889928721034960398234994761368852754198350829262532271303376153340949288444179810722558553056505217479432851629854305125871383770959023764059441814964017817709593609978827617686622722214498092531879509961038018996002481568926631037401745583341611245550073310022187365280066254292549657098079377514361816648258291622971039364235793559303703419587805504875309221848459253063159450337039633028218888102743548622697236793733382870325123297915850001469990927746542163215129875153855102313625569588262282592659497089263869488)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69453588600582905108025832348902007609602496504442621972479966546089461896141277210084656945022740999,60127351070435823495403791928075784677732787554972493214100762717152270254343350048495958938485929138547574549016,609280023460873688644576617053243581019723319619447466988899758699043675865074589322883642893302296062489,609280023460873688644576617053243581019723319619447466988899758699043675865074589322883642908698143205915,5159836853800137316764074813981,334955235183432349224363921665279625113809662557962500647342599508232719425722478350933786479534577771029703004629534,492563259969010266074347863476289587035510005816601897927777349361602976022113551516213325737075889125935563044661791,492563259969010266074347863476289587035510005816628864456462729286221811657077301376288982812441892232736120049347104,334955235183432349224363921665279625113809662557962500647342599499251425418473531815949342975851862949974766929422881,334955235183432349224363921665279625113809662557962500647342599505239564072468789174452639942131630146774353156614690,60127351070435823495297863073366935886343438107824149638489268661068121487425834980691534721450185412259417795107,40888090232352581692427236531406204237525593573970031817302578389251302659009770410243527503503711911709952289316,4753995645838190659735422773797,4991221952191477257376371646900171415713573434322513649573066823173335572687702621875394719659572283956111910,3723877189607818858133502339624,5659071313056726954894351014887298145907452722657525128366813998765857664250665885369382716958471381766451999538176698922,41038396957650107019012163289600721795517061441727475880219754868928187420540782721232301943980118589761107634731,80118145535006691931093120420175289942808994870934606937597151803909984670419248414599540373070110194281138465325,69452720729527965731146638576880400791473578793528169205082917594205977086157426884726639251867937326,14274121330313343125339654678985121838117857839,3479275611749555806009808925782865945187953200,1676260544721728074391595157166590254883226663133915697,371662855671451453318552525198740392048278114611810513146895181613974842325878223230534975904211015545391625321611179021790456370,5376637732640971327893625589613166388143297731814713234127586228329100613320976772830606527766179766981468647403190069811,460482531588212056852991817371738204570189262868694156557334604471770097494581,170097539391628649598458890182258317919737067638850968022111148206707576660981269255006775,337644682622688423273093164504631355960,492563259969010266074347863476289587035510005816601896282272792040396933867144368958862820754340023492355699696052794,492563259969041623048118507342189620203962731731765022002422454580372714884440275424943347213658683233187947958348348,38182514079275919992080814058907674289241679473140523821478017301272543436854525528249372991131316514794938411582,40888090232352581692427236531406204237525593573970031817302563416166938973690037741022050773447958093624623868481,371894615992552173485875525842188216164914446071318404942173454977472179282169319907063978640694748824896941963979330,70273907754918977420541717077550247704732257418215703661653843692955818487762475007549019374760340035,45397291991281622432986998238684238939051037843718271157115687912644148177609652672836929438116626194836670753348,10293790745251323542197185059773941002224751543456265191878971452823010879577823534841377136407120480957475397,4660951429520617020328435580548300457978862393835751272707955708895912491700906234642175667172399027287337543,311059148824479106846003862107446717016,4660951425692861327158302497425253209135947201311099221967010298078785514750570597896488413073198611603499609,8578357880238647214931388934122935469624060534750883871766428863168679112243559093486193094011482,1110982845708758872300775971889689737138785146049379564986641995449857259939319637447386913336862420609627,303082807254484882779267789745174096476,492563259969010266074314566089204484457547364009892853710172167732871395090102808874236568313661987712776207650105950,4660955911744164781905674104127440127874282940227249380585510875740346958140383897815547677911749549896084063,38483182627592176467113231648271915253451004588312784183642397910423465244671058170876840371580234106175788001888,38483182627592176467113231648271900426635496569776274022535471342472026982641673405810638956591537914588057152097,4660955911744632037233840598501474310158123183640068493374591392650855666476725199229398655383908431090002530,38483182632078227770523155772264875711228068642907003763451167361683934110839456651449526133085794300984278755939,38483182627598191473486351597683223393499569947500537246502307927859115333136921569922601401577343290922026248804,4697654129344748103895658160189440969716751912533270761406069220978532992788434123026560367565345028372015717,4660951431707867745101499886725536976387066186624484834052650275402665659176832213357012041292860446803602022,4697654129344748103895657978019761828907641929061628511919592904017275431836461626859649334447404215852706407,38483182627592176467113230653261125312198486590472744857415415276516789222344888309539477309309768758058853444200,679722789401933321092136961555466013005787028260488623741576228447469401141259830004530690787403330442505868252654186,568963797081648111225378722830231104630852929847546276770204563408858730842065414650829183021923375884907,1307903432148279707620333808883692382500953886895532434672095499574635057364570545591293160130,9101171472046152681887956761913034458627602913989666969948028767406496701899779084405770178201093274515647171,38182514128554680323519827988553443940544897286071888100404612699134443319239231870164332982653839754197223975620,8807603649198956252712196337128461671617613329186340137733241833016243060353773589429039079309821166963763909,3631601682215052632540211461658006019943926239004339639950444120870567287005987788320019763701912410897463966817864231622,568963797081648111225378722830231104630852929847546291744019811777189515149907922707249938796458643925703,40242766921588976751982916153125576,4660951425692861327158302497425253209135947201311099099301515783846789586466696110430152000180017550703307467,4660951425692861327158302497425253209135947201311099099301515783846811365202874197834563859388700511627750093,27098388713229707026021020586584783,24130642357928786941123494534480147518530693842,8478221253777267257976352364148383843332218511729343165372318351098346159000061135267448846658259,8807603649198956252716673156993353387875404715328646113778805229034488494359687418572494736493416554541722324,69453588584277665357588833410553319451309156747952462634056385493104477918301570907832142585906965205,5120268714971372010766963157718,14036408005470609760508174877698783,2466248599035781614866368932586,60127351070435823495403791928258006229920655006902828345473232286507665948969959738980568004657668080998518205181,8478221253777267206093351883146630296570851353519354414512230645588474789808460321641123952044898,69453588510943372952316738626737195389508414288030551363639591958263724231827835518338790695807069056,8478221253777267206093351883146630296570851353522643373119046178494600053503612927952006492040126,69453588510943373620175882856326373554895976084768938292160829272691534604228834576528556898820140027,568963797548903444862428815940454273330009148657589928688066390659929907613561163325217216876286752959487]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 28164925839388529998176806826531527731217732043039966448530358923891045534938992578420291494141596601677350929778945137953190213392256015554978772563890005719779522689658875766942829969431469718169112668315285011642892425748229027608363851468211245006179124105371355747978795999775904615362784283812175832152585783140583087406969284596652726006442682007185773647750567532370230657900615976472941809008207731731805485865210593654308587914565437900823332504289964700536446988520033268908595171028160795667069164294400593217633480532189743196228635276273254049091069093973116269244115464629946282483743620464566788954075039634891151757529941745337785738144980095611617480657207478726160106577024132642135694223699154044594918772925359776187971126579828342596074502830836271992253119195355926806744421124063920053184814491966364042614244202221522574008949313782422395503340338119923983954109264338197715536324025699898035496909584059408939658936123217043036698265359784454189569828646432091904304886780272590079032436718081974048851309000595523555681612472579814762462657311192784401663356055475575264200205921823302137021750629850881617252008105530169281646067787462583775897588743956802787399529097987775138083380404960331839118145624000054114992120401695027841736444578373472829935567049319265965146203992158094027590613987249736724038602344655026102099360894868073297979669717809320423895776101603568733059801920099850150874654472420992527502221223780144992517273484944653504006018167035790321661381168716452748210059428935448926292908316406383343743996670691847176399443753679546012586461889436306769050318392828935165953401179157079055474388594414177410989265841021021403426720885224661852863671153138678649595760965119907132878035109715903222688759795265331947800572463651422140016243608460525554888293757357041266100466669344513413657775193701997712524073175591534606510111480580187729817738823808475916890425141159897940713676380780063636498512926025274562519592860632333172203745147483261501083983286985243503707936257767067330343381126259520431947004919399824344881783567376897421190018433618500044844769582527753229171183131178716772489079045396072350713168639358618356219536921371372641080123961354745501134670539476939837347588786300830631904039015645326369396860485823623235759898878222848693697266962624672312639731926147483153571996669195206461259900916362746407896385376609497638536039626412223966001567974248326065963404051811709156260939788743031728894593411595051437157900774308899119559265246880310122750459391894535764884598440751766618008922088382060377563536470177331617188422486760179293451828758301339607582107427297477517256353846166329843343066418577027176057821362105427465914794977474211402746557993639144750952262270795106982953500880576071472653714618833554898345016839096647490722441831254312126649341502742960679327753994008790491323238116157829297345305997271118869006470797333876702354421272703082552753043681027004858511980867816305551411562779164715735845822479361340941346592688008616338116287101438618206511174712437323031060936590265645820460034340680401780092412445940199366994336318819657389265145915996966151108433026948)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [312791155392479034898135253736719256823365028111626519242390706391458900553628368706487203439942359542383560020306999,38944762041267400769707977877269560,492563259969010266074314488678853444328621889415888429306618846262663511778027785081497206119154937122325550352935993,536917572205605335600376451815233169203301959310185261961332624144404798484212201155427427840563749544373231059840079,51023856409678112476033097291862573918800588038508649341770454536844520532,38182514079275919992080814058907674289241679473140523821478017301273167928506128027225964896399697192373710859349,568963797081648116696602315880032619941003882799371800265254095220637720453947978215358869467426424204374,4660951425692861327158302497425253209246415584427463261817149777015461705726952049880985283615842534305147991,8578357880237797282466034252489269059715752570835654116435370827905337979637494520348287936080984,8578357880239132882154445366390665335100766414477544473476191898048992065345993819557494396136537,69453588584285622650877124085470131337831177574350673910850881845565457373352440492983938228804496474,8478221253777267495152022383395055332194242396332346093665490040490376592078033773951213319072859,8478221253777267495118550238532740108276225899516091956713831987199175718619389542821608820943964,76360514105272211220663076940061283386328685043452534019721247227679749421408488528357675637040668402880872557661,568963797548903444863096689914214903781247295618484589345771005729346056795249392066336341626307618122847,1034939117892732846715962257828283960773926606459588556574527983836259486493286912207163075680,8478221261734560724128199588391720748490831723843242090324292856495452713735471517693355558546529,1034939118864082119644003352760225791751657094115242875280665477656264181283066318061289188450,8478221258750742737331007042395160985712541870458676763830144874472351330151907940401210435152995,9321347339181299708061551934631824948952831080159303375014426163304396425253380334091304747083585661637340260,568963797081648111225378722830231104630852929847546276770204563457859392165478195755593348789366648056934,568963797081648111225378722830231104644337839895930573952288791139582727587602896051959814934112292154471,1137859782614892520340727591473490099039739946726661504444679192185094285913845226773995492030912854600808,79967838809709166604508193661980772361296375372431786458994501464228241367978393207317566201111392861615303011433,10055266896298089159941573762260367161472726820250050861658017692314110144902226614543383986431416343363431530,9706655106667064285248219407641262164555693887090013261934246172848817463029846292317513868494631725772680299,9633263150955381996876673138991595382450203807436628265974643329988435930995014778459273274795107703802932332,9780047062378746573619765676290928946661183966743398257893849015709198995064677806175754462194155747742428269,72151925796941501508868749539086198708578745878892676956573295168549637223375558454385909434001579899281517685871,38182514079275919992080814058907674289241679473140524424643823077012657062336185077615399474076486379887210376305,568963797081648111225378722830231104644337839895930573954116649446262333640084246020117705634785934814322,4697654129344748103895658160144968664382784754563191515541420421640735091521200677371809227471125791648099443,568963797081648111225378722830231104630852929847546276770204563457862715397726934874488971698595359206516,1191613656427102783389511610001039093156104912943121583119254904283774771298710152404673484640275174370421,38182514079275919992080814058907674289241679473140524424643823077012657062336185077615399474076486379887210376310,76360514105272211387537064121382383568011891227008047663557049158417204960491844390523135548118754522666276858999,1034939117892732817767939948499235104881180354287611593257031817426118476628890910228880665720,568963797081648111225378722830231104630852929847766995047147325802312511146027817769951684093469251447929,74556833401701907201503267245123595739738109950074686473646299940557131870318088930929878937090189657285465320570,76360514105272211220663076940061275975634973855216026911178206671653646812129469927361577111755291896440575601787,9780047062378746573619765676290928946661183966743398257893849015709198995064677806175754462320265334744001660,568963797081648111225378722830231104630852929847546291744019811777195497324945874023929591617076028615805,4660951425692861327158302497425253209246415584427463261817149777015461701739186932887823058222725564458970238,568963797081648111225378722830231104644337839895930573952288791139582727587612799572274097976311485148287,69453588510943372952316738626737195389508414288057494512591226294227601438448308220304959791272406144,1034939118864082119644003352760225791751657094115242875280665477656264181283066318061289188481,4660951425692861327158302497425253209135947201311099099301515783846822254238534518415103158554089265414909058,4660951425692861327158302497425253209246415584427463261817149777015461701074410685624474664787641859141905540,568963797081648111225378722830231104644337839895930573952288791139582727019616196568756681556792071793797,4660951425692861327158302497425253209135947201312907223426230892972544093967446071204823818516995742164429958,74556796699002082770026141793166619464902944837139722337936273049446319428876907626054673713940283019454469745799,568963797081648111225378722830231104644337839895930573952288791139582727181934896938297840370768880446600,9706655106667064285248219407641262164555693887090013261934246172848817463029846292317513868620741312774253706,568963797081648111225378722830231104630852929847766995047147325802312511227157456184558365789258256592011,312791155741131144582427245365996581674563678445082523227579116406984949726710273041478919068013860406386770648870029,5568289090780637766386785989062376583836166813935619966474721585385637867238211118426306265617984192139029718493707742350,9101171472046419716934094449642198581317815893566729908623236477894564893699898315556953961872203139468340367,9101171472046152681887956761861149650993620835738819811339919743996123757705740703347037745501219799336856720,45615444409196395885640610020393878011618537334457317940850329435973835981876705395696261435711974914752250654018414626057361,8807603649199423508030416548943967501733460150986354996130456009500145341139994628438623518500296682291440786,9321347339181266333264115670359912670760354525357752906472372157886601049598051139218412426939446470776040595,568963797081648111225378722830231104630852929847766995047147325802312510496970898575438130334544443845780,4660951425692861327158302497425253209135947201311099099301515783846773248260785920136700203035551510695095445,9101171472046152681887956761913024507082366432837228633222768020510821118075165419591440928019365268996336790,69453588510943372952316738626737195389508414288030551363550361750226814263999605526662628735298153623,568963797081648111225378722830231104630852929847546276770204563457862715397726934874488971698595359206552,371894615992552173485875525842188216164914446181786788056729493368391428700496262398700834151292203612488245501340825,23078538182517876637507542939698057295969034939801803526557953725844920888812509035302997493820292221372604172471055148542407208308157594,9780047062378746573619765676290928948096801131705884635937152319813230537960458901132847751376994236857691291,655096535529137492824131122478946487183739907050961206191619340652607192582684385390274688604797268906008077905538204,9321351819491236688675296607299590706853736317167536406176526988547834280796574211121280416569910196185443485,568963797081648111225378722830231104630852929847546291744019811777195496675888954828678132051012388760735,2562385144524212933223432427688523102433016530894579106502100571315303929074958566652521287611470450065703142317487140000,8807603649199690506409906662748731041713860764043331592439086747712044395452578382495497810828088194334043297,9321347339181466582048733255680132680916822088204613176779741192212383066390008470733171570679135814365064354,9780047062378746573619765676290928946661183966743398257893849015709198995064677806175755495355947860988374179,568963797081648111225378722830231104630852929847766995047147325802312511551755240423941454079211461520548,4660951425692861327158302497425253209135947201311099221967010298078785508768882317962576182133974803792637093,1042709773810401344741184533665265530678552864574166131078670594288971956338051711945319574819778150632024903662367684000212161863369850445999270,45397291991281622432986998238623397140967311479023019954511028033633545155971846176724258233400789043833267661991,656327848222774820299514842482075975115148648903163236586835436206166641250852365588135377846360800217628573098421416,312791155337428336575126028770571667777467838243967171145748907608152040898405415047809611609118737235699433279171753,72151925796941501508868752523511336287827645852448491670336256669818984942062574402796767518525147498072378551466,10293790752360522592238494164883902583705398535005579278242043956855582850424521164979186382759626169674476715,656327848222774820299514842482075975115148648903163236587840115762829664221378790807128497395431870393830119116483756,72151925796941502243122447249533220985846789902425624885576443601736281749268017216681601499587561451229865421998,98213256993959615033114370637136844970398373777972450923856768066952073710976959892222378925249649148910594825940727979965105653233610159048774585003183,13384328711059844967829503571850098399822931593167472368973311636359723489260304411398221634579743,69453588510943372952316738626737195389508414288030553191408668429832461097157500651054758679889947936,9101175952356189843931017564650987060292025893966617646975329677231802073506571725170862811550064224843705808,4660951425692861327158302497425253209135947201311099221967010298078736508772821999618086195388377416060743121,109644487562831274242234102746309101308135542808834947207258656594601677200665140323590352177434045906,898207642114713801079119398195236321580440909627287738159004048341542512375232871223023101373096818486757,7358117004203735438068790607446443633445601890879343310574291328699112092753141555416925451687371977621876221,1576244471909271761515994546747827283460312557486193218516180646436137854626827833756726344922145061971375863008265884831918348775642032890818047]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 14706801314759546972534910163965884968705815760923666569943197512870836873788033873319345294905958687964049610448500483289578688389649387593225952918569940692828698232180468203755197427040720177976831851424295075427354039969481671822780237437674146573833860566806843887157091494717153462119121514930751897467488356492462131429877825783277563983187616442067434001283504227009575519363306199501843487551934906592678794405031198467226292246811190115029577368764214907124730801259335326710156741577725329001530657006974309221533688659817729347504532607976432786372788299944230377937443119416940380054271513863507166860959836893801764796213871006372873755139794589196867865913734893911557700460328873066486448912386933558717761628757665022835950928196036302693949628633872908593158282360295693606490356094573776655697111341597463399298629841613884731612721101372403781322980807798654062535257804925583538334761233814754788879916553415117013801863179664457863525827570950496327268001864819523078837486786020493549926694138719926040772857651949530596960447042996579848585676909717337654214905776086149843290692040845190457989719130716317436209148546558446367131727091183230018939046290327503058921568854377103637153646562414393614174998167243519533691743389395295926829438404945501144346186900157195073090110006338127479211368992154552815396608894980107345184698559485840619240082366897651168923129460946473253722580661122954335752576496093046298709811644640945275938136994905558309478036335490077927593515801342580058273776921542092012607812237179599180569053858492806939828237351654300706981135445735712961693209869710332827627362718744433912486117647920096977258830752377797554243742498172760172340141998642644676546493220642518018718290676069360049363086766404141748196527468272094583008023500847284713104811605719671294182485165333807307458184482645656764331257319382451412252909066089879467428503481230354590563978357278757934186719885695732832922123438974671901192468045088346446611296202672550043501919595220253939509575491668782145808140656137912455570760415602528915767984036843780294696316520624815950173978225138624049955705665315592640346071530900515241850734594598329716971770313679508184037989413333027179276890400001018421970792260931602174453243804649619156211650605185216253776344092737850524789643051179350013294229339842518851745737267933115648676145693591757670786572239615115651583639836188896609690828847064236350248860497746871664577600198281763780394769692772695135144818436733540023355924614572680914057703828576410480134542078170117497434999115463695839165417622296701188489210611571478566640594570335406832066033629546192763956274573319211491464020756567093612931086499176931921637676391421357191066070454351693388092935115552481234867901277735477434138571925985044536369589846126849517991853623173897543772830061741677505641700023108224770998125976082032670355628305709830468658398810185024818510858403153565642469622410472138518878637333700923352632461372419219631862730877833866751559787207005927675814168818892891177053927904668228132681319141215530382423901700950542101362864550726325305153916106456297995784456630433303783737589862897389098642799428111031182202608427833884465608276774483116554954345228229324536)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [329669314529127008577261581697711353420,568963797081648111225378722830231104630852929847546291744019811777189515149907922707250064919238442856013,4660951431708335000429666502508965324442087959463787833622786050986712425581537396593706783807655651204771409,82973973315665688609880000189876207468452555108387782186490657670313882328144058295439788243917345334126870376137,568963797081648111225378722830231104630852929847546291744019811777195497162686597194716138133711308828362,568963797081648111225378722830231104630852929847546276770204563457858062450684768473682348807820738145997,171958756179495750442732408402938931242035375481622812885037924239420454463673406962556725882550563388462298066749091685928644314,20991059123643656849678516182248378864633091635909369124602750041557723930885111882585553377452117995828538757952349948456758,2373976629551431589141508342992676754960183,4398428751508318909234729610842617727736344334549971531268537956665762638973474474629847505944512895982652016717279113022,38182514079275919992080814058907770631878759006203969782105572144084367996188153912523313012794824173365087022942,38182514079275920859862224494414472013264935783814578423681808531453878398418873534997551014443615852713165827935,4660951425692861433088650268756776915314302919504523994113845927719211409373895825264579835850340930039164768,38182514079275920859862224494414472013264935810781107109061733150289513362168733610654626380446722653270170513249,38182514079275919992080814058907770631878759006203969782105563162790360747241618928079809330080003118429011816290,69453588510943372952316738626737370635744371622793496102723236892286904070812179284964723425160572771,38182514079275919992080814058907770631878759006203969782105569150929014742498977431376775609847199918015239008100,38182514079275920859862223001655516490255100800405706506842422708157169173705033093518367557915972063394300800869,38182514110632894630514238538352941354151172588899772919429176978569797573481600413180348338261669224158924484454,4660951425692861327159795559907985525964855771160948382619789843570444491858828020840362800106614641882410855,568963797081648111225378722830232540248017892333924320073508667391394319159679515034348091938790013251432,69453588510943372952316738626737370635744371622793496102723236892286904070812179284964738821007716201,45367528243375334316064412721410322321687598902964152037637065602478039675432378729400485098075268092474496555613603785453418,568963797081648111225378722830231104630852929847546276771300912731415862194427797615952714357697411133291,38182514079275920859862224494414472013264935851214445493391007777316327745981384594222946666237868608290465886060,4660951425692861327158302497425264969711762573999508030042183734244264494933957205978609565904511244699807598,38182514079275920826564837409311894050623129074770360818500179799872946387676231558240127600542202693357771272047,38182514079275920859862224494414472013264935783812932919124487325411723429236316184492568278577982272849817218928,38182514079275920826487427058271765125148535070345957265178709591989634312652438818877933093491612242700474101617,4660951425692861433088650450978329103181754849839655366583415283114906035983586309873646007589283380982820722,171950055944647096766930906089115435512884079480801172396996291388495876553970422435364215671343525937545275968554870607423146838186174558067,4660951425692861433088650268756776915314222031436196213003519084135972748408737675477237023071470724722044788,38182514101673915661798947624352761868077478258640710473552242257778712118656946123098117647972829771049946165141,9780047062378746573619765676290928947102949657768043450546547475645338872807499209136684571942836732879286166,8478221253777267383958144570682227614248947232888610121537906666793582107481565613915802376974242,78915691732626489318413706354619149373032069590520858754986943653780301980358951746083112601036058155761071665061,3683344574236374331654406451434580410816135785817874397181527998041494049081372582,5013508843535256683809500303036756878384052833645407554895977413400739571622901572577800829402907608585879228973832056747,9119519460974340231988977090156488977176053793888635878887882054606212149724210429705375931297121664875212730,612000591251831031186068081820792569226589380726398991547369069132583129373391994940875480814188740592033788179099647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 19714443075736136600191117944373973343326084587011015119255925061962978662321655694680384516609093657767518001444718492308486788572357060681556468198437968960041582953404958558114744252807569110431303390245482115301793714412664560832786728940617673397909542277028760049544052399137609113437643270230867264404418408441940536262976799676433536586314124877392221127356303128653827322023567958186542504217302185098216686497526916213708998656545043308324349682451935128867817460286883109342890989517232588150973716774140403342595877349027018286105486064895836343273173051236990640230623805371698610901852362926035997106054047844680835746763005228041739241227108920761441060749309565381901511185314661686226790740815643095869478523201404415858582594276595066025180252691305750307399490732936976438071069794305421312635939061821960284596275619666662601205795959765314607378506988607595157769225844103219829724042685777043922666300166570829553805625167305479999511231499311691065176258844925428209334862950832823731421492682831099222064662499360200634096447860725330719057780183535895668326832169969117187955676122700929646788682201817056532426193532848010571303062635376544233520128823034417634719773952120347163642045892933171602345708349063752185584670216459072622231194805173479734255182061326240448835482602887798153993242543382191321314123448294325445784792845100292511443077365723738122466775367713727796995001848044565384780518198480525069591028611364082171053976636190164609520056944298563508197934091663675217626235694262502448648230231340419414873299778396591802523710676108008500083818817819097476213313422463717947334544923416383783197462821749720907677224197340613135430605495122142393772604864854582408927796547695775735086519215895427515445309512361207143088979413406437125179404569483891321836125158610300062371401769384214708986739328626695021077008836480423415646241534944089853296389186773749862882210006374392953189462434729543367566875408925436456639775873160935220807424244611658164509788495197077268194356067749719361132068049007403929652862589140886102051165987108985462066476020630347975634030420509646526491571359854792169680185949828962803248181892472410009568849903901194496242725436375750017628002261572567334928147122309598846641948140739547445368192996808578525528883135788397234719642147487643580614942059724832410896299770061002113281203717461289573759426378134845755045818551365458031917735526338772684603900202027225143855515890052865095518618799164427776010113872280026519639033736323295029920451776558071759216792326691636370100865249621767771661367200660111038121054142262833366406605284915778637337924826554702420026819563398153584766088929556304035237758130927082080369054882708820249023460417478543394480598470051924759612688066456935788985146364294374942484291671159302276880635940681334765490946076776425316663754301499653380258634926602868763981986971178487286434045407671880931068224733592840265418705680295411535190912386567925086787743197854800772792870661591870935963396100612)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4660951425692861327158302497425264969711762573999508030042183003270400265207320430812634463510524746394611858,568963797081648111225378722830232540248017892333924347016657708255950283647853149805336770915752619389077,4697654129345215359223824290313052431922275764154909484247263870685803070397618112910616045370202355463729435,1408686130622429187626863889636875724734753795944907648243649554741547714223824671922841283252550906873993476759994679180538192966078,38483182627596004523142909570385689818711870479468227940287549842404041556606114987021178989572719547314006503874,38182514079275920859907042270015470713547102068726365588974213564688493341807553160733847004118308195911302492612,4697654129345215404042099096671710627314047758018704857074171015037813265182040981715179784892508335102865861,38483182627596004523163280927406213384112582442359833291217066144252173237645698930640014141886043750585036026310,38483182627596004589929172087745329347647158325665611897839994215046899788495838298679215622929167632452068422087,38483182627596004523163280927406205973418871254123326182674025588226070628366680329643915616600667244144739070408,38483182627596004523163280927406161509256272598235179660255474887041973885529672157670135068944087774873946010057,4660951431708335037097310665812230761757224759257917803122743184993217938948673663030578286230952398137962954,38182514128554680690687431490539922396919603285602315921173192198758653545204558551920146579928887608904289202635,4660951431708335037099797403588942107813059810031754956459156729879167651844453970328530597113256828456776140,38483182627596004589929172087745277472791180008010062138038710322864181523542708091706525945931532087369989730765,4697654129345215367372964784874226206832443398524228947746529876692959576141658922091644565511928002621059534,4697654129345215379595180642881142724443117528980497914055340238688577079958501618217932364091948239721443791,568963797815958862357137083517600237046016546990409632483963207254921380790597135120343131224415219593680,4660951429520783902469728685904867889278004594016362204028449127876135638777196743012709214185310408725869009,69453588567983864284600727741375190448979420993395676247401371816491833959808538471676674145291186642,568963797548923816219449302468669912850958719080312349167229308813785386632984925204126760241075088110035,568963797548923816219449354343526001596555817489134232015505823511145756057701169607309278386544747590100,568963797548923816219449354353477546833036969927470957276252719186729580671365983936559460114550266900949,4660951431708335033023238713195133445088223096440272261704742486583177983567381993456766499457223680269070806,573444107586085859280252092306079211256016946878147984577162544492101187464006749029192809085500594958807,38483182627596004523142909571903451767430438771535027762870741810048089544333991686216402662819336474519039750616,568963797081648111225500273031198210406985430328420778850745462255078459603867552507343197801799617720793,8807608129509460633406830142030168893924670339003842730262402676630012665354332636398668707290689542343995867,38182514079275919992080814058907674289241679473140523821502552198260747179981129766578321730661805800891969810909,591068576128544786375659087864693001441304869065876249312789814148926351434111647838798467626869053358995031910887902,568963797081648120178411346371762399035672728970065645247582829029087118478022756424197773341630954320367,568963797815901824353635475730011279579605548741471614719501521477165593822855455037107966179803303883250,4660951429520617020313016860184201405573389839291841297146430480698119993554588405930873810768666312912777719,69453588510943374045208818111435588989527160130063160434783966530196135146238236973436698311440577023]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 265897137936765163916417630011078894414504674004815576723766530915262667658607858731958010986391803343059327057201307290230247829437748699939815798067201894215995146295841535123419893755167414006894816878866444598604783860598055020168890701540091695046655555455562063772384495898500749272509431807074063037911664522912040229148192164440546961547080811905333860125455629702509723949574661394185026849834353826903363376198244858480609195795900746498651143093350466008705318579660500759969629938193059104704314551467836357518249095596360731619114278156769639928010253347686653573847698652784485204048087429758977089825496132791373768042883020049954839355510138676620140469372604163381534133599212733287858608845996865102633432386345435418281840994751403376626282568242982270864625055384907596329796544004840369748252663034606923427952291531622750124884169404154368971772417506623736277687449656894594923394554065362436687238956269050111244258219916075999996529586353017799848244349544213072822854410849459017630308375884799437315446479299653124845647599735823415124085137695374270612761287130107482333897854370887683794265446297719924455371305189100755384233188232467865758994552967302374748140087647874783686355135563889791462514603568615263474507815299520907848651839985362623791588959814710713279456260092861110782518834634898255725970914918678079339950367742773430226303112410474550181900537084739324154199798670689806526778479437400718004375780150260565383174424733906298097950097598538531374323068580985992060705934175916649968996744363631566049378220254079548068514622036740642724107097373829239789418447307575055054800761646948230953647598930804792651137329659929680190567782878003135992443269020284605652304281331170020853443955423115279840016167739788471333753655625507308258009116156360600078608562838290986931782302257223837878868984265508074175697771783217026804374594391775297496318212722372619557071492013585843496272417133759971087068863360321408485048111566894377429211459193386098564264682054255231555729056640514982267380733673514937310048539578547374680669405726954169466435048702427493750029926079813907913660193651899230544422226634331818970677021160929639141214166457810678032257732970746451397263742272116634930311379941292011232051867887581428613276024010022744050595155189106074138516457212885666748933689627139098017093705004139293951670694326285556783139825790985781356674339007672734671825665200823749858616321078415643488324767361488119995324138458699453697748419488830481349812807686155163286241774976062811093476054581251234835134272040478639304160777587504862845170079866085244106173265727686234058223866086535262364992227134874487739301501814636601386705200286882984232831006230533615682512076642584606372999887050175371685864139383010380196994393953987701533076989918939618253823402586596463976812320369564629467231111571282631316054885478441621417323963249074736459309513)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [568963797081648111225378722830232540248017892333924320073508756621614319608446676043749326869261967274527,774433390571090737790565627514676408012276123254845644512494925526537891878802594119644204870293025020929699751823201137378818645091384842891837,38182514079275920826487426560827015566056079536939527172299594580011185664927937058424182905775575768283427746451,2955875760530580520768193165258267598326506306264452071655801850762864609422404798862896117353285191647015432369039907397316282266269,315254232085266469053853721749620492702762542231386979635056587002755885270982545445404792473024944680632193818669761,2582562669242502894328731743898765702053351263441396585675401914727139127449889316248589015391930876148618091051922600687,1034939117892732829528074011664161202587608519232477234604764635030238261886301786032557896527,299840463885652532904375120,38182514079275919992080814058907770631878759006203969782105572144084367996188153912523309386017491443461268812627,9321351819491236721267872228703242942243653615091486016933086051489271907668591876465558569068115062111187797,4697654129345482414646789007857378910111045210248742859950636032914497509802217836950203212686731209968038743,312791155447520761390075169682382331329451351921518692978999900535372092870079404542115130420698309844931488239432536,1463414912705849022429138941913475828464530239746883702769834692160509104284280296008453372150966821395884324808746555775256300399494073818395490,4660951425692861327158302497425253209135947201311099221967010298078736508772821999618086195388397207270044517,379773847114225313501139165746296424635594396869163521221084647069846655369931893321936377709148889831542584221701396770020504422,69453588510943374591510328969190909037664796841610188835296867373422447433470105511770229481524015976,4697654129345215395891468453416220090459088644508442927206147804429861438151277492818674788766815309933949802,4660951429520917422030829609663662684966479871523208084252235232637980798648599622894404602539503033253999469,371894615992583532921237835344555894289488802609555522838814944766926349868541499317735436340875421908990770699940789,8478221253777267206099686250770218378090420962903222910355002211839430954124344531784652581614543,312791155557608694957298123122977897028335592581363000679288776710169462724588267046869030366926465693439357995824081,26936040320434881524086893888025555,4660951429520617020325451155462613253939411966480145542545872618650013706751317810839804049938499862001726421,844453221389543130753108056512930230047249860871750905210487299731779368139406749153061914824836219253719,3046560694210987405196292307699205866822979142216240373271475000155253128282504320216746106429499800110177058288994202585,15577732467927930598208705726165982,312791155337428336575159476902796324750682375095293542500291304271564826328173692812244249877102297728147942023476195,171958756179495750442750796708093130923441622944115104476845472069226478790533103479116577803978068082519982113925432888325682149,312791155337428336575159476902796324654339738015760493866483506406851081538721889008360326908784351513725384377086950,568963797081648111225378722830231104630852929847766995048975184108992116792860975665076220358393396835303,4660715593630780557198633557984067063191088783867259398838269317209586526105937150055725286745193997090482703614343230444,28796536023008520575535641803490558352125360478939039465137715768239257623191208101993529237997161602370891241127329297884792348932110192174458494427238688742290431]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 53207072581351729452127775476059835480037168654996155885620711231738864670567814816845857402507521104456150711435165906379886719717971603152291122065589889800303869037276810705592365208954171903636571567033037213532186837032770402590936190876505521578777551907462120935812131025342993504645926373427471588669718114568869840663863723350174711702382922094521853585545501614202164260799794279438825980424181762325062640425547145951201638119692456549471088000444658593546499010402352587766899786060149792394442162063203627470910677050764680803377415839211889459687446183140414327237288908774748577968168571590132909663681595924730482496720784203279552181705123805913496005728510112569024967718880402041221535683782672878325526480282572774922076030524938487081638145539787044334909767672502592684391943992268041055244376522768545529074122046504964873104125797884292097721085892542039651469034412135504083037239390918318334697244997779704361761331995883152266921320581662787764465613763699270460197761537681488472526085689737206373397177071328512201161769680311143089868116632979090291017792706385554085117531581143047240227159918821220419384801460639039429155886641171888642793983414442959840404953145195137263840081549885400281047575397355887293347347809218194706269979357598727978239732216959473828095702502056355144553001476473302687382958956301556359255469288038036233620660603846746735864098385710977606052834506719127792932773093659973918196686282252517851057918624866667576529372736769374370666699091556749759688787546460461094055927735949980578088249011568312646713289335435702861993413367910250474382808885279170559401270275970496976838532434104635943461896150531176482604428147134185312742426126782484476674688705788932199869860422062587316767122890488649349922436434739123017400896204001993719252196362623928333885173751395650367334932522067976512335518674461838742727518333660371025089175328545794342017647476525680393096498917226744818195350465826429489266949708001257492546855384312643524696054493770194874536560122400878025765319452902443979950552448192274588702714582814256972502732964287257373121568114011440247280222372776820884902318016149784819944457572285977751894615685627861791840969455733799083591094157501296539227196944528957728379862864151599086598061543829429535792178560415292226434143805800162795197455868120200201943133357322007514888278556917587509015843204953741985480956390349835424888677783768660101378983424281637153625555070825719708982710017017993384786270331247886687535695758850605329536413006662833021189512096566382928528666628861981883730555854209833235230048771010656566493555133383292614600181848505673067505922420524561947258755927282146658173895335736796025093077898333679803231924805616208583279342841039557035741911083873860710966074907927700328440794163771529226612126700827793949679702264902821833471600224675968381627234927873006986507804507425017219016)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568963797548940112507259919071810149812046379202877061909555805864527825851740408070153680811978838357184,131550044910990470870158491205492859315199674889536,45397291991278341489975039775657741231068657967690234978071972730088980992137816688882731628483123152209202754900,568963797081648111225378767297109567892468922507587300019556777346649324042250803807040254427734149805480,8478221260739914251304102181501005189735933234791157332704516158079237739304573886005001576363498,3046560694210987405203401139557213169947719524486097866260010569372510725942505570574520768325534804171248161563842033133,4660951425692861429024028004066393316726456166138597290397841028705417821716802542809308495813550673758369262,69453588567981377546868480557476056875699586077703642765334645370468441885547011688170807969173321199,36601618988123808380400,46299132343063493449484603308764265108300772998764518689446698766820377436174771356951504221850635550534502823410,568963797081648111225378722830231104630852929847546276770204563457859391678680553390293158406624003601907,4660951425692861429014578437600954048590830013369732685530336831827696544561347391976689066256170510153004532,536890516939992131396158883460116060989409436021325285048154101280799983642202918758069751610572866981194426921104885,36997412994932088985228958893356534,8807603649199690506409907209168844663729444422628017222202715467001863541196398252829742454640239319128847863,297881407410818624973420717635359645294982682249097324590279333597837079645574751923061369632745428946433491321474302372244207096,360824677799143129976586079743440868936341101838922372028296124360701246267383398298693373700352196245973562488557604500897117689,1419778842146177923113887891248256082033482080398618743586223475078903797445175495419514214051102550459871240530798086078537442375167]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1438610565865311349912936493357739382197399676545063610736872170960943461014817573020050826310137949129698194584136967058594577666837391923642965431383859435948996120303879819393002452102386554773646805244702665243887956154137213679277939263670940965655685441605839947953628722824660292551421348851972959147673946604458276334250398625531382789043307159924867338093786324789388521193370341676660864977614467593678872590057501736344709370341344219768909308685724886202334574171159425824918289711463228094475421559327124729193002953345292059770003481424318498298077834639630640923748668006230504321506150498936443440504535200134266009090075136932226054543532485153793816976289387289561230809449070095745332305835266350592398736558410502438463448620367879417353737574681097475534218050449617702913349747555823974754966856633624575241297693215287894523203395954009490328611044441297793543669410553920970710908109788827665312612192982015384303950531943954391264539487392971416492105681176025064847146162518641383495244998526257794121433933314036421583463542194566326617121014853630348202895164159137194975049155688943164813521781651034818984851616048121451631444360976253238853698310825592596751430957763122048228745784287898697828901546264185427906115034434685715506837958278970598248721817353571697698995385956552784820693549796954646386083007278999171041016372291985176956171192398376605013708182702808219414727539083587028178724245464199111634223260641553628146363561757629333662178173838005940670175021247365883478750072044703677805800849591949815372007850939983057453155216269557411218818162857317298724771556096620004207068680715206228062644947622368202239860123284592975673238555043001579998230578003710199617111001075558875598142836941924221191391156160019935132277664694899724739875934125052298190212305346290441822655186218742664481707497905335212956921851050394575795343413667196103614349811028976840839748513834198503439774732069265548023436311610302558270950013719343143639570116090280396676059634118830353746028218646036003331240069173695772728730186235782898069950497235085007178411540169757948057184453998329412381957482952977328920534821952230353162899493587887607400992010615623859210180258475484393128500698344176457843935419782428368420796645220354224037756190735676915977860141168085832106644213523109412185503923246534656689205994261716548345792466267800464706384414107489608725483010557046717766482928834064331583701444658064467318968155301890154050562252555076602444886311459075137763256742081905073715946337313144863724155852789208004665469003940768903533820315560772072849211586595621355009967022822558201884812437306339135817465747435276745091074012126748410532944857811550066420154593056717433819000902697470932111785400060753515189011905715662571058761683689188908636013735194285216872416855985711973034693443619867915564939375389445201384)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [69453588600580916179345470781095369453481282963049859645423754900657753624327290159058901213988894214,568963797081648116199157595949239010006325587939606302388924693554950824577232310761794705144413671241223,69453588510943375441672530354035607267773168715062286760047684737046501029822384412507530020304041485,8478221264718500142614058212239010220674156214057390223511489313794246082291176371020410451506703,8478221260739914251328528069418619973285616306690698022891878200228931731893434295919648876639760,8478221253777267465505629035853443172653083640826720186107959279065590930350659218425204845950481,8807608129509460633406829898944585636461298693899173686656174135793357114140964160745236881102725762051585560,68544527687098608882681550774681823897219302866523082360851111888226520015630394659137747445072134182485054567966,568963797081648111225500273031198210245206003467286500697605748976527878920363027737241480375236680594976,69453588600580915815080193201449719903762792957780074651413527956127045325270677703363174244605343267,8807608129509460633406829777720466051911031054352454475879990882851580424508898557982110474185586836794095142,568935008988132392236161322996100782898331596463617227213705658433717698182748847079902131150509968177450705521587753,8478221253777267206093351883146653334438196435316576347196140185803496202317430487701533688444836,69453588567981377546683205070856234537354632404490958091448096612074001754808396780917725062567671737,4660951425692861371977570978685138144054755699731146549915267274834455494054419893732811812581687287368234938,568963797548903444862428875242287556763106292656808040847036240164244641450545503067055781764858330068930,2562385146478237154380602685906305187975823747750198096546707458090366615602899505312849249421746955617238053313136670674,1425324181534409465919458075627528283548740229761513434600921618791295269515025224568641481024512538210907723115715482716688594614260,14084053150214847471342608843435300869617752719414090857132457794039056298003590969730826828762148304314110685113828776555558661831899135]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 275244089630020244843664474292060991886509390122404819017032121055460323393315733422748548262435081166899256450935274625770992948525555344719963632800133696862079442329761473899974305370259504027174839788132185189265459131748076778315685124826859119021740514231606704706778234790394727938517124490897846045192873179010465963490481742883485231286598925104846446584969483814822505256075913279816788329967983895407634989620110719323914136221960302079009424522153111923788667641744058231349149316862944040973493887151815564346621394328034371467094553476599802543570367460807849324071225966096548924805700196392271661204580331286391959656578518300219048633683419813692953395653992186755733559318109072604367757132248040301775964227064872682049301760543590622521910655539728300073575033091091553408507869374606940859635386129711603836339762028605909207310186704822269375270710654447784367655400150234858276055746789640753969773018339522938201225809532231294766975463075248886785202636988684004643377375299676188018155306083507683100617602365214987099306870758498825070649592251219608992162603640822085361036603124470949285165672655083598665839716890656041271313939456501236764451139048097115353804144446492423878821670065412190874873511923436286883382791630651515653984151402396575898729213745793522984007240621879514331432736218358623670217323318040881205353942045537192899226235349600439518676783989861392080236941496775156149643721088589903178135072577737056138910997603884984922658501806473475029063173613660929976359179667622231057638290823913349982481441418079695348824918217242684868944116264146968164028659589626220062420587365478767459018597999655744739446253536793110173799425874030122711054846627772639317263118411391059478736050190046786908712062396718987646331163364722578627153054991108932800697127420882852133012990729837516935289604491998040268208567594546984305906097373388079361687864163851649412659288404072861300858284032580282072407736371509065743967866130433961354569797211755468670371432404443679575265285753904408350828090933435558909655300218847724695192816950925036289481721581970966942140507703230755847578123323401134001802807468751217001392863572009436644794485939661516774814215116459313998761965557802561292918181029432913934280527007870263579798132933602729994248479913461730199127820925019908268463054444435073805275075594390633645095376305006774288924505000344811150155753801746494354568144172217700725208923212085502682174832140343987996149302573302087812112141994508978644679750118749329794499330464538534467256319997204561266093377480252816958898220957069628669993294805083229048826895916873655501354739104865950939487624638746866303169990577849250999190143136590923279600874801067605466570789189005628767164582573431416323737053092530477512127688604419593851047199189674276192823924261274023354559953079200456477357869458334608952999248408445589215798689141754156078410048268273732)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [126335341539640235991676924871603105911178162001361763693331089122262916508380221552048288]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 161 s20 14336 (Replay.Compact.unpack 161 14336 1838974588108882084961471793771388207924932210360220122032948033781199762606666214254360696417306730416894822582922615182730949507932311275112871778704294228125212506029464345185506509860853352837771799931650982794102173557537885572307976606493531418801657748088056364063542085122533211126632790800363136486144203151878044213474601316483556258907854697526565458444539285062648554311807621339700339603521575227365580991377437111491190011605548675821800702608613876955939568496771673143863292001000190419042484430070318417300435999363847181966303467255821426141692426136605115532246388756859724493771700319726639045288350761270625421585880574323827253362369800948057994992573258200611502047021424847160568141995978267329302165117231531282079562609909204135474171064742148725921538697495966601704065011505736851580734973916869443045143373475154980864254240123470598888897762160818706528)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391879435199882443980350575653200916096536992740324671496 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14496
  rw [show get s21 14496 = 32566525367594646634391879435199882443980350575653200916096536992740324671496 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391879435199882443980350575653200916096536992740324671496)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391879435199882443980350575653200916096536992740324671496 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391879435199882443980350575653200916096536992740324671496 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b36,b38,b49,b56,b61,b62,b63,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have b23 : total t p u 23 = true := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b36 b38 b49 b56 b61 b62 b63 b65 b76 b77 b86 b91 b112 b113 b125 b127
