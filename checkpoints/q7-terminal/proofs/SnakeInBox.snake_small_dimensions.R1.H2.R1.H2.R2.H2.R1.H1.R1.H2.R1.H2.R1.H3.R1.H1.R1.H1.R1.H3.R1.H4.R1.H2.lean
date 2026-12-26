import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 12644987756547))) (.fork (leaf 12645390409731) (.fork (leaf 21442020302851) (leaf 39034206347267))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4309255)) (.fork (leaf 4342023) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 48933166587913))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 43433863536647))) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 4292879) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 47830836387863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342039) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85216110829595) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 35736342749209) (leaf 35736342732825))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528894275589))) (.fork (leaf 723006552590849306451524206596) (.fork (leaf 4227365) (leaf 25841275035655))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [26, 2, 50] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628003282983) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696619459446849542) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 92915779313703))) (.fork (leaf 57727112224777) (.fork (leaf 92915779313701) (leaf 92915779379241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 52, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978543932467369525284) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4374825) (.fork (leaf 94015425208363) (leaf 737863646672391242176757252106))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [23, 53, 85] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358443) (leaf 95110776053797)) (.fork (leaf 95111849812005) (.fork (leaf 25841409253391) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 35737416622121))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 757673105447744466510940487698) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4358451)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 35738222026805) (leaf 35738221977645))) (.fork (leaf 68723839311925) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106107234672697) (.fork (leaf 106107234672673) (leaf 106111529656383))) (.fork (leaf 106107234656289) (.fork (leaf 106111529656381) (leaf 106107234623537))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106107234623521) (leaf 106111529656377)) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4292929) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 48933972287557) (.fork (leaf 47834058006599) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56630151012359))) (.fork (leaf 44535523123271) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4260169)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))) (.fork (leaf 111607611514955) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 53, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)))) (.fork (.fork (leaf 4243795) (.fork (leaf 4342099) (leaf 46734814781461))) (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)))) (.fork (.fork (leaf 68727329235029) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4391253))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 846815668756404478286534066198))) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 66528440164439) (leaf 69826975096919))) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 47, 59, 63] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 51133398278171) (.fork (leaf 67626206978075) (leaf 67626072694811))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718556701)) (.fork (leaf 69825364418639) (.fork (leaf 4366867) (leaf 124801751228515)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 124801751212067) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 65427989127267) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 67627280851043) (.fork (leaf 901291679355675726399020826668) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 69826438324271))) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 38, 22, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 65428660183123)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 63228563054643) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69826975260759) (leaf 69826975162455))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119291)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358525) (.fork (leaf 69826975227967) (leaf 69826975096895))) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 74225961426947) (.fork (leaf 89619258433539) (leaf 107211444477955))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 4596271))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 114912723607693) (leaf 130305886625933))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [70, 86, 102, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4538767))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 117108257235077)))) (.fork (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 100615985504407))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118209782145159) (.fork (leaf 1005271996146404660473263865878) (leaf 1005271995260933923337441165334)))) (.fork (.fork (leaf 119311441272983) (.fork (leaf 135804115935383) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4522391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 87421711769627) (leaf 102815008776219)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))) (.fork (leaf 4522397) (.fork (leaf 4571549) (leaf 87421577519247))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 95119098552453) (.fork (leaf 125905424130181) (leaf 1039938548413022026771641434148)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4555173))) (.fork (leaf 100617059377319) (.fork (leaf 100616656707719) (leaf 127005875314855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 1044890913106887354177939357734))) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4555175))) (.fork (leaf 128104447402121) (.fork (leaf 128104447402025) (leaf 128104447385737))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92919806631977) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (leaf 129205167038635) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))) (.fork (.fork (leaf 4555179) (.fork (leaf 103915460059277) (leaf 130303739076749))) (.fork (leaf 130304812884109) (.fork (leaf 1059748007188411278802929418284) (leaf 1059748007188411278803332071468))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 118] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748006745675908585750626348) (leaf 1059748007188411278803332268076)) (.fork (leaf 1059733499635840533035654152236) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181))) (.fork (leaf 96218744414351) (.fork (leaf 131403384971407) (leaf 131403384938639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865968686)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132504104607889) (leaf 1074605100974796305447552958514)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4555187)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103916399648923) (leaf 138001394393243)) (.fork (leaf 105015911211163) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 139101174472891) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 106115691405495) (leaf 106115691405487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 106115691421761) (leaf 106115691388993))) (.fork (leaf 106115691323457) (.fork (leaf 106115691192385) (leaf 141300197744705))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557171265) (leaf 106115557105729)) (.fork (leaf 106115556974657) (.fork (leaf 141300197728321) (leaf 106115288670273)))) (.fork (.fork (leaf 106115288539201) (.fork (leaf 141300197695553) (leaf 106114751668289))) (.fork (leaf 141300197498945) (.fork (leaf 1109271653573455062324326301856) (leaf 4424129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 125907840344261) (leaf 112713432342661))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 127008023060679))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 1124114240803434059977488121926) (leaf 119311441666247)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4473287) (leaf 4506055))) (.fork (leaf 4587975) (.fork (leaf 128107668906121) (leaf 128107668906057))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128106594639945) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364104) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4587979) (leaf 130306960629957)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 130306960629901))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890896077) (leaf 132507057660109)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))) (.fork (.fork (leaf 131405666967695) (.fork (leaf 131405532717199) (leaf 131406606491847))) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)))) (.fork (.fork (leaf 4407763) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 123709890961621) (leaf 135804653068487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 1163737994057486516208356474966))) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 123710025179351)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 123709622394969) (leaf 136904298930329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903761928345) (leaf 1168690358493065901385463300184)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4587993)))) (.fork (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 4424157) (leaf 4440541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4587997))) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4538847) (leaf 4587999)))) (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123709890961617))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))) (.fork (leaf 127008962797667) (.fork (leaf 125909316427875) (leaf 133606166782051))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805190037671) (leaf 1203352075904991068102371623014)) (.fork (leaf 4456935) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 131407546245347))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 129207851638955)))) (.fork (.fork (leaf 139104396091627) (.fork (leaf 132507057873101) (leaf 132507057873069))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 139104127393965) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4555247)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520560) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 135805995344051))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 88] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 139104933028069)))) (.fork (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 140204444672243))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687))) (.fork (leaf 140204310192311) (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556429942))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407799) (leaf 4522487)) (.fork (leaf 4588023) (.fork (leaf 136905775554777) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238745) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))) (.fork (leaf 140204713140467) (.fork (leaf 140204713140459) (leaf 140204713140443))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 140204578857147))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 139105067245805) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139104664527069))) (.fork (leaf 139104664395965) (.fork (leaf 139104127525053) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 94] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 110, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [118, 110, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4522493) (.fork (leaf 141304358985967) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204310388959) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002305)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1204243) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1253401) (.fork (leaf 1286173) (leaf 1302559))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 8 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 11 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735))) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 22 (by decide)),⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1744981) (leaf 1761367)))) (.fork (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 41 (by decide)),(Wedge.Fifth.gone h fit 42 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))) (.fork (leaf 95119097569321) (.fork (leaf 110512260587561) (leaf 138000051691561))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 19 21 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 35 (by decide)),(uniqueC h sub rfl (by decide) 19 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111611906449451) (leaf 138000185909291)) (.fork (leaf 110512529023021) (.fork (leaf 111612040667181) (leaf 138000320127021)))) (.fork (.fork (leaf 138002199175241) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 20 36 (by decide)),(uniqueC h sub rfl (by decide) 20 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 21 35 (by decide)),⟨(uniqueC h sub rfl (by decide) 21 36 (by decide)),(uniqueC h sub rfl (by decide) 21 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 15033524320))))) :=
  ⟨⟨⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16643981323) (leaf 17046790270)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))) :=
  ⟨⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 117657408552976))) (.fork (leaf 123154966773776) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11677319187))))) :=
  ⟨⟨⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨(jointC h 7 0 47 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362501206) (leaf 15033589856))))) :=
  ⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 0 25 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 35 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 0 37 0 (by decide))⟩⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 17046855806))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) :=
  ⟨⟨⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112160387203096) (leaf 117657945423896)) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) :=
  ⟨⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 47 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 62 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362632278))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 16644333688))))) :=
  ⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩,⟨(jointC h 16 0 47 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 17046986878) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 117659019165736))))) :=
  ⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 16 1 62 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩,⟨(jointC h 19 0 35 0 (by decide)),⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (leaf 139649252048936) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 123156980039726))))) :=
  ⟨⟨⟨(jointC h 19 0 47 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩⟩,⟨(jointC h 19 0 62 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 100067638165556) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 136351522422836))))) :=
  ⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 22 0 62 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046))))) :=
  ⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 26 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))))) :=
  ⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022))) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 123158724870216)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616))) (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 136353133035596))))) :=
  ⟨⟨⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩⟩,⟨(jointC h 35 0 37 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 47 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552156323916) (leaf 139651667968076)) (.fork (leaf 123159664394326) (.fork (leaf 136353804124246) (leaf 138552827412566)))) (.fork (.fork (leaf 139652339056726) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (leaf 139653010145376) (.fork (leaf 138555109113976) (leaf 139654620758136))))) :=
  ⟨⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩,⟨(jointC h 42 0 47 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 62 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩,⟨(jointC h 47 0 62 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139654889193596) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (.fork (leaf 2695179) (leaf 2793483))) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3121291))))) :=
  ⟨⟨⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 41 0 (by decide))⟩⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481739) (leaf 3514379)))) (.fork (.fork (leaf 3514507) (.fork (leaf 3596427) (leaf 3678347))) (.fork (leaf 3776651) (.fork (leaf 3940491) (leaf 4071435))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071563) (.fork (leaf 4136971) (leaf 4137099))) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 22079995920)))) (.fork (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576))) (.fork (leaf 26911834128) (.fork (leaf 27448705040) (leaf 29461970960))))) :=
  ⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 0 59 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩,⟨(endpointC h 7 0 7 1 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2301971)))) (.fork (.fork (leaf 2302099) (.fork (leaf 2433043) (leaf 2433171))) (.fork (leaf 2482195) (.fork (leaf 2482323) (leaf 2531347))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩,⟨(endpointC h 8 0 22 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531475) (.fork (leaf 2695187) (leaf 2793619))) (.fork (leaf 2810003) (.fork (leaf 3088403) (leaf 3088531)))) (.fork (.fork (leaf 3121171) (.fork (leaf 3137683) (leaf 3285011))) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747))))) :=
  ⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩,⟨(endpointC h 8 1 42 0 (by decide)),⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 61 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3514515) (leaf 3596435)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071443)))) (.fork (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 19932577816))) (.fork (leaf 20335231000) (.fork (leaf 22080061464) (leaf 25301286936))))) :=
  ⟨⟨⟨(endpointC h 8 1 21 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩,⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28522512408))) (.fork (leaf 28790947864) (.fork (leaf 29462036504) (leaf 30133125144)))) (.fork (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 32280608792))) (.fork (leaf 33354350616) (.fork (leaf 33891221528) (leaf 34159656984))))) :=
  ⟨⟨⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩,⟨(endpointC h 11 0 21 1 (by decide)),⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 35 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34293874712) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211)))) (.fork (.fork (leaf 2531363) (.fork (leaf 2695203) (leaf 3088419))) (.fork (leaf 3088547) (.fork (leaf 3121187) (leaf 3121315))))) :=
  ⟨⟨⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3514531)))) (.fork (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3776675))) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4136995) (leaf 4137123)) (.fork (leaf 18858967080) (.fork (leaf 20738015272) (leaf 22080192552)))) (.fork (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 26912030760))) (.fork (leaf 29462167592) (.fork (leaf 32280739880) (leaf 33354481704))))) :=
  ⟨⟨⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 59 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩,⟨(endpointC h 19 0 26 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159788072) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (leaf 20738064430) (.fork (leaf 22080241710) (leaf 23019765806)))) (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29462216750))))) :=
  ⟨⟨⟨(endpointC h 19 0 61 1 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18859065396)))) (.fork (.fork (leaf 19932807220) (.fork (leaf 22080290868) (leaf 25301516340))) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28791177268))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩,⟨(endpointC h 25 0 61 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462265908) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 18859081782)))) (.fork (.fork (leaf 19932823606) (.fork (leaf 22080307254) (leaf 25301532726))) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 27449016374))))) :=
  ⟨⟨⟨(endpointC h 25 0 26 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩,⟨(endpointC h 26 0 61 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522758198) (leaf 28791193654)) (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406)))) (.fork (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2695235))))) :=
  ⟨⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 21 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (.fork (leaf 3137603) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723))))) :=
  ⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 0 (by decide)),⟨(endpointC h 32 0 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481795) (leaf 3514563)) (.fork (leaf 3596355) (.fork (leaf 3596483) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776707))) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 21 1 (by decide))⟩,⟨(endpointC h 32 0 26 1 (by decide)),⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071619) (leaf 4137027)) (.fork (leaf 4137155) (.fork (leaf 18859229256) (leaf 19932971080)))) (.fork (.fork (leaf 20738277448) (.fork (leaf 25301680200) (leaf 25570115656))) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 27449163848))))) :=
  ⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩,⟨(endpointC h 35 0 62 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462429768) (leaf 30133518408)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792)))) (.fork (.fork (leaf 34160050248) (.fork (leaf 34294267976) (leaf 18859262028))) (.fork (leaf 19933003852) (.fork (leaf 20738310220) (leaf 22080487500))))) :=
  ⟨⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),⟨(endpointC h 35 0 62 1 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩⟩,⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 25704366156))) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444)))) (.fork (.fork (leaf 28925591628) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 33891647564))))) :=
  ⟨⟨⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩,⟨(endpointC h 37 0 47 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933085782) (leaf 25301794902)) (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 32281116758)))) (.fork (.fork (leaf 33354858582) (.fork (leaf 18859425888) (leaf 19933167712))) (.fork (leaf 20738474080) (.fork (leaf 25301876832) (leaf 25570312288))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩,⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩⟩,⟨(endpointC h 47 0 25 0 (by decide)),⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704530016) (.fork (leaf 26912489568) (leaf 27449360480))) (.fork (leaf 28523102304) (.fork (leaf 28791537760) (leaf 29462626400)))) (.fork (.fork (leaf 30133715040) (.fork (leaf 33354940512) (leaf 18859622520))) (.fork (leaf 19933364344) (.fork (leaf 25570508920) (leaf 26912686200))))) :=
  ⟨⟨⟨(endpointC h 47 0 62 0 (by decide)),⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩,⟨(endpointC h 47 0 19 1 (by decide)),⟨(endpointC h 47 0 21 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 31 1 (by decide)),⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩,⟨(endpointC h 59 0 19 0 (by decide)),⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28791734392) (leaf 33355137144)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 25302106236)))) (.fork (.fork (leaf 25570541692) (.fork (leaf 26912718972) (leaf 27449589884))) (.fork (leaf 29462855804) (.fork (leaf 33355169916) (leaf 18859671678))))) :=
  ⟨⟨⟨(endpointC h 59 0 21 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 61 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩,⟨(endpointC h 61 0 26 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933413502) (.fork (leaf 20738719870) (leaf 25302122622))) (.fork (leaf 26912735358) (.fork (leaf 27449606270) (leaf 28791783550)))) (.fork (.fork (leaf 29462872190) (.fork (leaf 30133960830) (leaf 30939267198))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 19 0 (by decide)),⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩,⟨(endpointC h 62 0 7 1 (by decide)),⟨(endpointC h 62 0 11 1 (by decide)),(endpointC h 62 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 26 1 (by decide)),⟨(endpointC h 62 0 31 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 12644987756547))) (.fork (leaf 12645390409731) (.fork (leaf 21442020302851) (leaf 39034206347267)))))) (.fork (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4309255)) (.fork (leaf 4342023) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 48933166587913))))) (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 43433863536647))) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 4292879) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 47830836387863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4342039) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85216110829595) (.fork (leaf 85218258542619) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528894275589))) (.fork (leaf 723006552590849306451524206596) (.fork (leaf 4227365) (leaf 25841275035655)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 727958917284696619459446849542) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 92915779313703))) (.fork (leaf 57727112224777) (.fork (leaf 92915779313701) (leaf 92915779379241))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978543932467369525284) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4374825) (.fork (leaf 94015425208363) (leaf 737863646672391242176757252106)))))) (.fork (.fork (.fork (.fork (leaf 4358443) (leaf 95110776053797)) (.fork (leaf 95111849812005) (.fork (leaf 25841409253391) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 757673105447744466510940487698) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4358451)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 35738222026805) (leaf 35738221977645))) (.fork (leaf 68723839311925) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106107234672697) (.fork (leaf 106107234672673) (leaf 106111529656383))) (.fork (leaf 106107234656289) (.fork (leaf 106111529656381) (leaf 106107234623537)))))) (.fork (.fork (.fork (.fork (leaf 106107234623521) (leaf 106111529656377)) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4292929) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 48933972287557) (.fork (leaf 47834058006599) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56630151012359))) (.fork (leaf 44535523123271) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4260169)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))) (.fork (leaf 111607611514955) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)))) (.fork (.fork (leaf 4243795) (.fork (leaf 4342099) (leaf 46734814781461))) (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)))))) (.fork (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)))) (.fork (.fork (leaf 68727329235029) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4391253))))) (.fork (.fork (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 846815668756404478286534066198))) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 66528440164439) (leaf 69826975096919))) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 51133398278171) (.fork (leaf 67626206978075) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718556701)) (.fork (leaf 69825364418639) (.fork (leaf 4366867) (leaf 124801751228515)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 124801751212067) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 65427989127267) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 67627280851043) (.fork (leaf 901291679355675726399020826668) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 69826438324271))) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 65428660183123)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 63228563054643) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69826975260759) (leaf 69826975162455))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 69827243696219) (leaf 69827243696187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119291)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (.fork (leaf 69826975227967) (leaf 69826975096895))) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 74225961426947) (.fork (leaf 89619258433539) (leaf 107211444477955)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 4596271))))) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 114912723607693) (leaf 130305886625933))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4538767))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 117108257235077)))) (.fork (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118209782145159) (.fork (leaf 1005271996146404660473263865878) (leaf 1005271995260933923337441165334)))) (.fork (.fork (leaf 119311441272983) (.fork (leaf 135804115935383) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4522391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 87421711769627) (leaf 102815008776219)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))) (.fork (leaf 4522397) (.fork (leaf 4571549) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 95119098552453) (.fork (leaf 125905424130181) (leaf 1039938548413022026771641434148)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4555173))) (.fork (leaf 100617059377319) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 1044890913106887354177939357734))) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4555175))) (.fork (leaf 128104447402121) (.fork (leaf 128104447402025) (leaf 128104447385737)))))) (.fork (.fork (.fork (.fork (leaf 92919806631977) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (leaf 129205167038635) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))) (.fork (.fork (leaf 4555179) (.fork (leaf 103915460059277) (leaf 130303739076749))) (.fork (leaf 130304812884109) (.fork (leaf 1059748007188411278802929418284) (leaf 1059748007188411278803332071468))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1059748006745675908585750626348) (leaf 1059748007188411278803332268076)) (.fork (leaf 1059733499635840533035654152236) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181))) (.fork (leaf 96218744414351) (.fork (leaf 131403384971407) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865968686)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))))) (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 1074605100974796305447552958514)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4555187)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103916399648923) (leaf 138001394393243)) (.fork (leaf 105015911211163) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 139101174472891) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 106115691421761) (leaf 106115691388993))) (.fork (leaf 106115691323457) (.fork (leaf 106115691192385) (leaf 141300197744705)))))) (.fork (.fork (.fork (.fork (leaf 106115557171265) (leaf 106115557105729)) (.fork (leaf 106115556974657) (.fork (leaf 141300197728321) (leaf 106115288670273)))) (.fork (.fork (leaf 106115288539201) (.fork (leaf 141300197695553) (leaf 106114751668289))) (.fork (leaf 141300197498945) (.fork (leaf 1109271653573455062324326301856) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 125907840344261) (leaf 112713432342661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 1124114240803434059977488121926) (leaf 119311441666247)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4473287) (leaf 4506055))) (.fork (leaf 4587975) (.fork (leaf 128107668906121) (leaf 128107668906057)))))) (.fork (.fork (.fork (.fork (leaf 128106594639945) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364104) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4587979) (leaf 130306960629957)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 130306960629901))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890896077) (leaf 132507057660109)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))) (.fork (.fork (leaf 131405666967695) (.fork (leaf 131405532717199) (leaf 131406606491847))) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791))))) (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)))) (.fork (.fork (leaf 4407763) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 123709890961621) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 1163737994057486516208356474966))) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 123710025179351)))) (.fork (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 123709622394969) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 1168690358493065901385463300184)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4587993)))) (.fork (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005)))))) (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4587997))) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4538847) (leaf 4587999)))) (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123709890961617))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))) (.fork (leaf 127008962797667) (.fork (leaf 125909316427875) (leaf 133606166782051)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 1203352075904991068102371623014)) (.fork (leaf 4456935) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 131407546245347)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 129207851638955)))) (.fork (.fork (leaf 139104396091627) (.fork (leaf 132507057873101) (leaf 132507057873069))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 139104127393965) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4555247)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520560) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 135805995344051)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 139104933028069)))) (.fork (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687))) (.fork (leaf 140204310192311) (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556429942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4522487)) (.fork (leaf 4588023) (.fork (leaf 136905775554777) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238745) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))) (.fork (leaf 140204713140467) (.fork (leaf 140204713140459) (leaf 140204713140443)))))) (.fork (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 139105067245805) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139104664527069))) (.fork (leaf 139104664395965) (.fork (leaf 139104127525053) (leaf 1257824460501553204927940493436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4522493) (.fork (leaf 141304358985967) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204310388959) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002305)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1204243) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1253401) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735))) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1744981) (leaf 1761367)))) (.fork (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))) (.fork (leaf 95119097569321) (.fork (leaf 110512260587561) (leaf 138000051691561)))))) (.fork (.fork (.fork (.fork (leaf 111611906449451) (leaf 138000185909291)) (.fork (leaf 110512529023021) (.fork (leaf 111612040667181) (leaf 138000320127021)))) (.fork (.fork (leaf 138002199175241) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 17046790270)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 117657408552976))) (.fork (leaf 123154966773776) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362501206) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 17046855806))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 117657945423896)) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362632278))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 17046986878) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (leaf 139649252048936) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 123156980039726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 100067638165556) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))))) (.fork (.fork (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022))) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 123158724870216)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616))) (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 136353133035596)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138552156323916) (leaf 139651667968076)) (.fork (leaf 123159664394326) (.fork (leaf 136353804124246) (leaf 138552827412566)))) (.fork (.fork (leaf 139652339056726) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (leaf 139653010145376) (.fork (leaf 138555109113976) (leaf 139654620758136))))) (.fork (.fork (.fork (leaf 139654889193596) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (.fork (leaf 2695179) (leaf 2793483))) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3121291)))))) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481739) (leaf 3514379)))) (.fork (.fork (leaf 3514507) (.fork (leaf 3596427) (leaf 3678347))) (.fork (leaf 3776651) (.fork (leaf 3940491) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (.fork (leaf 4136971) (leaf 4137099))) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 22079995920)))) (.fork (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576))) (.fork (leaf 26911834128) (.fork (leaf 27448705040) (leaf 29461970960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2301971)))) (.fork (.fork (leaf 2302099) (.fork (leaf 2433043) (leaf 2433171))) (.fork (leaf 2482195) (.fork (leaf 2482323) (leaf 2531347))))) (.fork (.fork (.fork (leaf 2531475) (.fork (leaf 2695187) (leaf 2793619))) (.fork (leaf 2810003) (.fork (leaf 3088403) (leaf 3088531)))) (.fork (.fork (leaf 3121171) (.fork (leaf 3137683) (leaf 3285011))) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747)))))) (.fork (.fork (.fork (.fork (leaf 3514515) (leaf 3596435)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071443)))) (.fork (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 19932577816))) (.fork (leaf 20335231000) (.fork (leaf 22080061464) (leaf 25301286936))))) (.fork (.fork (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28522512408))) (.fork (leaf 28790947864) (.fork (leaf 29462036504) (leaf 30133125144)))) (.fork (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 32280608792))) (.fork (leaf 33354350616) (.fork (leaf 33891221528) (leaf 34159656984))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34293874712) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2482211)))) (.fork (.fork (leaf 2531363) (.fork (leaf 2695203) (leaf 3088419))) (.fork (leaf 3088547) (.fork (leaf 3121187) (leaf 3121315))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3514531)))) (.fork (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3776675))) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))))) (.fork (.fork (.fork (.fork (leaf 4136995) (leaf 4137123)) (.fork (leaf 18858967080) (.fork (leaf 20738015272) (leaf 22080192552)))) (.fork (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 26912030760))) (.fork (leaf 29462167592) (.fork (leaf 32280739880) (leaf 33354481704))))) (.fork (.fork (.fork (leaf 34159788072) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (leaf 20738064430) (.fork (leaf 22080241710) (leaf 23019765806)))) (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29462216750))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18859065396)))) (.fork (.fork (leaf 19932807220) (.fork (leaf 22080290868) (leaf 25301516340))) (.fork (leaf 25569951796) (.fork (leaf 26912129076) (leaf 28791177268))))) (.fork (.fork (.fork (leaf 29462265908) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 33354580020) (leaf 18859081782)))) (.fork (.fork (leaf 19932823606) (.fork (leaf 22080307254) (leaf 25301532726))) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 27449016374)))))) (.fork (.fork (.fork (.fork (leaf 28522758198) (leaf 28791193654)) (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406)))) (.fork (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (.fork (leaf 3137603) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3514563)) (.fork (leaf 3596355) (.fork (leaf 3596483) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776707))) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 4137027)) (.fork (leaf 4137155) (.fork (leaf 18859229256) (leaf 19932971080)))) (.fork (.fork (leaf 20738277448) (.fork (leaf 25301680200) (leaf 25570115656))) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 27449163848)))))) (.fork (.fork (.fork (.fork (leaf 29462429768) (leaf 30133518408)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792)))) (.fork (.fork (leaf 34160050248) (.fork (leaf 34294267976) (leaf 18859262028))) (.fork (leaf 19933003852) (.fork (leaf 20738310220) (leaf 22080487500))))) (.fork (.fork (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 25704366156))) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28522938444)))) (.fork (.fork (leaf 28925591628) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 33891647564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 25301794902)) (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 32281116758)))) (.fork (.fork (leaf 33354858582) (.fork (leaf 18859425888) (leaf 19933167712))) (.fork (leaf 20738474080) (.fork (leaf 25301876832) (leaf 25570312288))))) (.fork (.fork (.fork (leaf 25704530016) (.fork (leaf 26912489568) (leaf 27449360480))) (.fork (leaf 28523102304) (.fork (leaf 28791537760) (leaf 29462626400)))) (.fork (.fork (leaf 30133715040) (.fork (leaf 33354940512) (leaf 18859622520))) (.fork (leaf 19933364344) (.fork (leaf 25570508920) (leaf 26912686200)))))) (.fork (.fork (.fork (.fork (leaf 28791734392) (leaf 33355137144)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 25302106236)))) (.fork (.fork (leaf 25570541692) (.fork (leaf 26912718972) (leaf 27449589884))) (.fork (leaf 29462855804) (.fork (leaf 33355169916) (leaf 18859671678))))) (.fork (.fork (.fork (leaf 19933413502) (.fork (leaf 20738719870) (leaf 25302122622))) (.fork (leaf 26912735358) (.fork (leaf 27449606270) (leaf 28791783550)))) (.fork (.fork (leaf 29462872190) (.fork (leaf 30133960830) (leaf 30939267198))) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [4021087984585618641893055467520,299846663685100533998850050,281815159173344405303521547842500169731,2795589178279578608743152335584827031729545696354209435655,4040896236944540014442923462669,4476666848432160529054062219327,40648345780556591932503439260586058,42512821916204311943080085215842390,147385978968,319035490701483669138864181300555681899,329669314647975301553575518833496035436,32453915510862602248068972507795568,249914985269416724659593102111327424739,396611798179790501635157495346807748165904225371987023084479058164,1785934792839017557938628384321845416169717,334986145461851586930232759772161773818,186104251976621770942652866670885540095,334986226591490000208748862462601466112,334985658515652789990457702792176603394,43242988661935772078342186262139218,218039642229454677151332828297475207803285390482398469657191720026761413005798,32886730854116157514563312765433374896712696566249,41657524977320113908159717963498964063937754141165,22717160465125501428487556505539057,265862476033365626952860601650311074290,186104251986539797038821883895201075699,2525698731155825208326818042357,329669314667782341296265542130132849142,36997412993723310739679069849522680,35569520371000612753914,319035490701483668991164112528150106620,319035409274727554664651217962120778237,334986226591506927531424742891830645246,310730538323096422138778111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 407845927340100997244251599759426772122915557932991270730177942254249461730265964731415685919835901628559386800632317776102054768639709003346905434346621232220978129593369901876673197221586699744804600939330752990056002613654038080484285460447234956963957506229890277773122472572370544825903581588356082811087244823766858474204257087799992947502212839852187865833239370700801848296296023013480838900735179616767215355203298618128002879984191270691773539526983405886534458821961929809262622815019882407251942032753777392867512485484334403087873026097308107515009484412391417275941138452131904396405256695437785695027524840508656999587849556295367474656353482655402841091750034407545878042299319480459429647714071182002934334395207227841977710223835117924091043993366632380300406524282754654299869294218177297437690221883105124012276750258516339897443612424955789671103272126865676368099349450993674662534542783416642161645263380339411264378435124654072351733106528480135528066124098217801947295225783476482220456451814607899053815947372261895489661000150619681623375989690328800321774893920831420388772715654267519021604867365592474121327157023081002831482848763166427889079637378495878851070243005610385042508730186616281074815923626578753245681232095793432398003848668709668975060555751184162983937200524306141262815825264907820267659753871403820054740078603866918923261207451871489388875722955099845037660255194923654559070188978170459305714133950234769791857518243600078306267726375232323059506347421892451885833635987325068604068010596702072656522295029166056462046373712612661727154588454938148596803500058093945705395401500543566087109156041243840543602511365742114781131463138501448890022253575902451062424164655471637107401614326952745336217374616767413513871145881735831802082101044011816018035201922572224872492799809253763417856489585360723337099654482068743148831128260692184020650031311163622770192595245640456289680435473299439651265489367841544507615094936096379519483188316571204749930514083780711342718918064257647047786875068300193046479965608315059853085760761390288056991362538704467547538200152284799895378843087515240913932257010676739352440058055522327176290631489568122682236878723752521715828277211442511655515043916988486838402187168639784455752560165768163387436686497039844654455607665214400010341020830116764211420903574551188630437448097757015543640659795112428591165682296987412207294868849672965102368955508102213897440823181076841714335156778155356680281734604043042993946959062947340200448573905924185508812095590089639775971068004767050062395058806256334909256071670938949316868954010573519851925947753966465243042651489936898114832835165763739527335452675273716097309256192543870074806577461771124105723225151148722528517949608582661761036135226559490032252113477581608108163785566782416668586297640887167491173306231845210940059193173269870584212837235480165528908340037663789332574211960175338898945194330186449582427594)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37930847710031327007232,138792112641,139865002498,281815159094115033863545688605492253188,2482854356379633716879521322909747768463877,265863855316467392913848121517423464969,45110475893359959425771834543510040,140940972569,139867361821,101210296862,265862476152207873676006382408867254815,265862476033365630199739766799394673186,45515906152365159449172146427662884,146314007078,43812540278438790198256112732475943,319035490681676628067450122950411293225,143085310506,3347527697054309484932488565292,2482854357434467581172826530653520412283437,145240330798,147384406579,36997412991305459100454209546621493,265862476172035466486209758873743004215,265862476152228425414939831104837259858,24016036927774563320228413881651795,337644682622688420911639707092166513237,22717160465124173262914249418281558,42918232394773811676058716882440792,2613538739826554216375616409903186559636064,284473939723086812436538625628543783521,203420443286891500060346404784964004168507443539269009592720281490146077443122335335322239,24831597080918599570369413344164703347153761401928605873051952437542538288015306396296,319035490404374431752070216153469817489,265863855316467392913848121516618158738,265862475864986437616253342092771201684,494487705428296436656476827,138793685668,1654198055548252716139235113090002739433664385024365465713477090585761503431339931767358886571,65841795526062656453290647508194413931388153600090240633347543772416921996293733265653868708323841146845976335020,562241828491209252143235206918056412881802125406692684453721379180080642416502594897970406924227766129325,571203542291093472783546008155539490059537015348132808939495967062627991089561303058378324663621099459246,69726994908562840427744531277676438690144725396556546025719741623599364339965320846216842007250735791,10029417158916787571281164329257021894716413613627085460155,319035490404372014638426850633068843709,265876511609364159655967186876778418878,334986226591490000208748882253810766527,40242836246227191659959081829176001,184168743150449764029975468500158152892448000119493,145237971654,3773474590319744712967305466571,147386045132,122688148173,146312434382,265862232723678548598829126245079847632,265863855356060921989595210821954704081,149533659858,56226991077920275010269,4991675297235271593199790232286,11182284813075556605964545660575170697285347266140484145888,1611705573869967105698885752560502811300580,56226414581983599497965,133425566447,2308629782568754278569007318326520428368624,291121621600902208966333579933303640818,84776373077103231986465578079568327562106046518006,338973910638288843731310175021873173240,34888270203713845317000629931152122,265862475865004573717246924568182395643,196739374185455023465907422772567741182,196739374185465904240987789000708428544,249914984615784381850354494976449843972,33103031866897103370584529874162438,148457952007,30507200271690417996945696361288457,265862475865002155865607695309296112394,196739374185465904240951760208252801803,40729594278142440278533253914792718,40242836246230734011422724123497231,303082807254493345407579024947864146704,281815159004983351034890149853662548753,281815159004983351034890187237057893138,319035409274733600474593113404538360595,2204197769158415745557270733969380885839123002197634508322839685303710612637998889939669357333,147921208319558998047521102637520612159095160407214845697652554223442476797169250181352800847321895702,135574295320,303082807254484882484119864774075093785,148459787034,319035490681676628510171989515533554459,2253086632590443411627713430491205961704358243645616978338107056088215763832318970888070894365,26612502229794678671862617197515551,147387618081,149533528866,150605697827,186107578291787098114609321638642324263,148461097768,265862476112593792714022118791179670313,149534315306,303081509170366727872543827391292904236,265863855316467392914352535669999932205,2177945404152109054947954768107927327216430,38944762012252738341072510657762096,24016036887874255726649669692134193,2700651024622608480868969384942470551835443,1851276981682246885505240055217591851062070,150606222135,27586176718507063225292477729248057,45516262685145530513867681840501563,2891948832027248034652402881340,149531956030,2177945403989849778118741404711951270417215,33103031891077095664547994443879233,1365027925357724397160820945371926855920017106687759174,32453905637567794908869738300445511,265862475864986437616289366491743654729,147384472394,271180036964461581656358234543937557324,44542310883356645489690779599475534,150605435727,2674006099871630507778622296912,265862476112593790500142602972738098001,265862476152238097264218605906458841938,265862476152207871757418897952702206803,329669314667782341296265610300122207060,4991675297234983329838289687381,33103031891077095934748576775836503,30505982130226771147785024806064985,42837340469862738669863241236419422,2232716272827276407414760153310489167451371360041856401460514648385258189889843850645216957288,2249012560637952296104907718817764192739783107191183891465603771980093240287950544294684136299,45434994447018386152554990564086638,138791064431,138790278000,138790802289,138791195506,138792375155,41944676733798531495709248820712309,41945152189828673927506035142103926,139864937335,139865985912,139866051449,139866837882,42269195287456958222492404841288571,42269433000960491897992718200411004,42269670743487100654289191162680189,145236661118,145238496127,145239282560,145237447553,145240068994,145239020419,145236923268,145237578629,145237840774,145238627207,145238889352,145239806857,2204197769158593602207001913672757873196650802530533293951608682094296851693157136758649394058,43893531317140859200334999466349451,146311123852,146313745293,146311385998,146310599567,146312172433,146312369042,146312958867,2220494056969091634247418299476655911127534749346961998327928808898545663036105583589136536468,2220494056969269490897149479180032898485062549679860783956697805689131902091263830408116573077,44218049870799285927118155486925718,140937827223,140937761688,140939793305,140938744730,42593713841115384949275560861864859,142012093340,142013141919,42918707850803954107855503203832736,143085245347,143086883748,143087211429,143087276966,43242750948432238402841872903017383,144159052712,144159577001,144159970218,147384931243,147386569644,147385455533,147384996782,147385914287,147383948208,147384341426,147385324467,147387093940,2236790344779767522937565864983930936415946496496289488333017932493380713434212277238603715509,44542568424457712653901311507502006,148457886647,148459721656,148458738617,148459656122,148460835771,44867086978116139380684467528078268,149531628477,149534249918,149531694015,2269382920401119300317860995998480986992769990794944468343196179683050814230425664537538073536,2269382920401297156967592175701857974350297791127843253971965176473637053285583911356518110145,2285679208211795189008008561505756012281181737944271958348285303277885864628532358187005252547,2285679208211973045657739741209132999638709538277170743977054300068472103683690605005985289156,42918886068220688735045050043634629,43243404621879115461828206064210886,42918905877679464124297081197401031,43243424431337890851080237217977288,42513198258443458378993460449383369,41946301012693421259463800241984458,44542112777886345611356556604085195,45515688248320401180953658309940172,44785739406633699313910045381366733,44217831937731452542039522345358286,20771099043283620086169228714021839,44137058832097216925039268753052624,44461577385755643651822424773628881,44786095939414070378605580794205138,45110614493072497105388736814781395,20771099043283620086169228716381140,20771099043283620086169229522375637,20771118853951321331077884498940886,170156843362579415745970414428601586647,170159358411083247937959207696434467800,170156843362579415745898321648043168729,170161792300235686138410081366589772762,170157411299761297377598508760310223835,170157735818314955804325291916330931164,44136959851301934857934275641283549,59180650076475635110878,2248360270018182584582919164895,26349307153878993680194208003906587074223285292150738008331292549241560489491509548000,1654198055548252716139014162822408935330082717786979265154945754554714747545245202767206159329,22718210241905592385379408646771682,215853524204576712473506579500601033729209486321264064084150692728813606276908056232596451,15553678317726102068141705236730690655790908488946622530003213137052859113525810557329005007606756,36672854840491327065958419338990565,30506655569610208934435771281085414,200933827104846185352358154735408471241642659065679050062501283875462011681971179664970727,4991683760158820860556136420328,4991683760158820886948710454249,4991683760158820886948711502826,4991683760158784831759117456363,4991683760158820886944415486956,4991675297235325671585865274349,4040897443361007893925282976750,4040897439819106924385876055023,4040897443361007893925283369968,4734189810298395324043813131249,4654951976229946064833425904626,4654951976229964090227051664371,3763492480381300689683561190388,40891863459698680045194428683129845,4040897443360881786538109965302,4040897443361007893924746105847,4040858754192879256252285457400,3783299521305050712456902415353,5051104882929962842485103203322,40891804018024022215632043527377915,280485769175771770241790212776003834876,2990996125904086208419263091709,2990996125904086208418188563454,279156378920707606418404036146239771647]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1838453164564314135347388743978265259043051525727236601828323890448167704030212030853078976818929539574067653126218409277543415602867918873570794078625356495585245199928968404874231424703799730246063596753980675484266214466787184740287019793485449405273959666070389667114528352714178976375027098758942400763164261868907898702983432383795443663505791801019060717893050577649852581575817168751242436072181837095438182780784550716420234568422554755553065764373842848494842518519192787712449531479516054459154165017954050910407023282522345213533601888396364314759398828344582956204206653334753163267063847986551884466040613378300070324175641877486664199100840180130815708460317223502794736162802802467166907282466509787999457007069704307755240460673372880383823367615629666629429235838089728553570449726750769215358896878767495416901082839036785248491136363713830944202762339018621190880324080295690939691193701044444251155591094937129448747339605195016399581662371647305252174560940050369626963638456769409346940968306017939300778871933458180600403088888366393197037048456006816292374079802726964202859538609354186692538231334018014509563854086056427931335843416409993102596376964714325696502729114425770653451515889767855688064578024050304710175369541890427625469343808586089476603187817348466119379914326356181936688639074728625984406151517323791481173472760694170096346972540820910674805477966551647194261956969931079771949386964404013063940580258780851265540772049610227719475473660054797736093080827868203686217463792863600570728514514930960759218938831806558691787518394627815814721782046492359768012406108402404004304304206991251420847984761816838813079529587383598365854232926628974806205319459994148902132268091782107108942447044536190669190710764280464267741461732980471952450184213297911776881299684964397471465039053891168223814413581228564166144293574942532482702223832476036497929997237848748018565132064551932075828558577851135928414772029493542176322184022758116085183806345829963468238070219759584196352698384426607884813939339366891292409038691581164327594146001945036776907812539206708723784853979796355840370814773383204378213104929174517345610395681267527193937552846824801812818963863738048338413500083492197955459591709890230483642771922778103447256964239351250736486706398587902132606920107656793971112924234102834228973880356452295965155889785779806980927720657873518316515486060471292854488654424063208153530451080084373182775361679040227417718222725015353645773830425886358260878951951003055135034718126519282943551792499698138017274771201601374245354524877513772006992952220639630700809774799997488247404671081215818951332465992293340289998860927313575839329184829623621106524598446215334777978765954828027287824516470702965228775866731192863446690867671776144466504190185071684539633566419087267821658940223127724199267987830576309314678382447152956251864646171768447999089267768571356881451132423693583718103260006154349435105047571141024385108238890402547596136414273457660626377638325720758930354702434889054346268823912882983845100529670566950051861295789586153775177988259284110081392347392281869950993849808422698548917197992729381968493714070556947790262992208223404597539483264718127240864033621294146242089489723167465038565342417618276246399149456746108426165009817980122406381235968805313383648149462937530482353383825497171177538740997959019604614984073772819815343600068913943723481528946349671752565277104190090973778613684812507542703603018507017073690346084980349765417752275131055889970093822192021035663169349581284395564167778068741067456826268686109151829610350614773073687386849642750189642236239319224485957788484035564699420372112182047228484218136500354734639695766194116061433509205189601056279143639188793439567270125033278296876505602167180126154042391760326488904415386416146336480873018782231457254693562837662632557757846418660809710744571257646604852653024506509210305957624029785384526084076371844425754169282595604836990951342108065341115212933962606790696812239413804020212209442891337425951289542522557429383308648033754839051981832018171321241131288404)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4892646137688395506226247963648,22717160450618391376939224295740417,3387146613719590219267166639106,3387146614605033934805225116675,3387146614605051960198850876420,3387117599499919468166973690885,2773092081736095763897082188806,2773092081736095763897082582023,264533085590115235525574396691014423560,2773092081736095763896545317897,2773053392567967126224084669450,3367337155829644687171580990475,3367337155239348876812875338764,3367308141019678125712682390541,3367337155829698736964179203086,3367337155829698736967937299471,2911758290802637286683556647952,2753282622960706511864854680593,3367337155829698736967938872338,3030615042274309120559030014995,3387146614605051960202073674772,3605016810178294777413279028245,3307908780684086572791647114263,3307908780684086572792722691096,3307908780684068547398021354521,304412197529351250052039954364388152346,300424026853304951324385557357011276827,3882421773158037992859834127389,4971874301383395579727426819104,4714380351523042100809141457953,283144549279841255679351079270186554402,4833217761362263787724288037923,3723878398533908730527935632420,3723878398533908756916214699045,3723878398533908756920509666342,4674761433972263605541853205543,301753173590698434359696468968049153064,3723878398533872701730916668459,5031297842006212819711761978412,4952064842608042356492755145773,2990996125904086208419262305326,34401264537855839076643503055574063,40891873363221060489675871935042608,32453915531416555043027916178330673,22717160465125501428487556505998387,41216391921714895130815393932153908,40891873363218994166107041290753077,319035409274728764623614601508596749366,30506001937267399695828636403504183,33103031856013376667035917302731832,24016036887874255690620872673104953,3367308141019678125712683471930,3723878398533908730527130326075,265863855356081473728528659517924709436,32453885830527166342785339377587262,225985959678008653015776373916385317951,166629385419644090801189083922766481670329281549376,84776373126109209735063856481785886260521790346305,281815159173344405303593612030386639939,1646049911642966650269857144015080831069407150396651651024053645055835416692541768309506839620,32291636424574613711617968346076229,122688934982,281815159173344405303521543444454741064,3367343200458742729527102575694,1365027924599411942807367939304759144180458467222623312,364891908741540593091378091121184085073,2177945402285968901788788544664274152723538,30506011840787713996911622384948308,22717497184816186673604562641917015,2232716272827276407415312333469673958190407260413212619482981340773507334815163976018542728281,1269246953295293873207206911175704464070579233743967323,30506011845625926573037897893188700,33103031893493618976058963810030686,111667484618768851207540421177471931489,2436540451517046901664355390565,16876708003264511321536722106848360,4605887305034409347771755902019208987437807452419193076218244535768662106145091771455936837119405669153772649,3836087548218650282393803440915119821295817835,41378651200962255605637966211028076,329669071140206929202052464347744572526,329669233399483758415451884722773824623,13630809339458528983141885960885362,30506011845625926320801134388352115,55639722121949175288953,41472622673340239647867,5051103672675887547364136162428,281815159430835933474880638422035305598,264535763185106448378442290108093797503,40891873363221060489675871934518400,37930847710032938407042,251163473982218352947502764208054652282805063954151747053243311566895638122391607045526660,247184888090940059810259706222880085562001414747772965313719599751750362146291340041262214,36835133924360283479665662222242951,33103031866895037335248278162510984,15659525655501925509137795014300812,229281251580187740692665945289594535318384993319068447485862896583596620253840138522072206,21156323123231199712302316513870330060265878777797180103522446275759522660386167557803810894152584053261265753764732609238164,291121621571191648023484453335724659861,265862476152207873676006382410477868185,2204286293301929019004540573787716967353916674945051209534211935099419661484570512701098824858,34482394204079429426728637911274654,40891873363221060489675871935501471,40891873370475058129221416012977312,1723457278743477029197917551504767639830976461292473553172710539256076625893851427280387576993,34238985495088146722386423364818082,68633035655604453479943880809025299268108705105710241123452608434947997489324877862067196344819782822,41378651200962698327495735240266919,33103031893493619390405524838421672,4991683760158568623784039519401,271180037271510610378740736123195659434,33055330551602466854432436790583954542262760199784942186451720506988200302839986702825654650033283764278881064517588547540143,32291804823107943934244923040175280,7224068506856297649,305741587833946313483445275512317285555,562241827890462898290114943947785126976883474989894993756655414429018569883413725101657605600903994807477,3971621163802630309371117049016,36835133924361464179372770690438329,1611688953327247546187051095222266043143355,168832401381554651715684046042964956348,33103358710874244301639474783458493,40891873363220617767842298336122047,34076706411219190236621586443637952,239227716308383473535773590252530952120394116335015401834672176121459810194090806032733378,1625679551879599553706763338164494475458033778729407398770944794477652562560369512202564539587,3005544021489071280474716045484188733641924,24016036887874255834744861137048774,167497332467755364138630339294851765448,142242000547817781380734565951855662282,30912175072736603231053363565302989,265862232723699100337762592535651816654,1611696933888469919870675388316972138894543,19148843016445345784024781799429330,303084186705935610504063659309661426902,3836087548219055970208420950206956899867399383,40891873363220617479581127268865240,37321971159045143031472553543996634,149091008780065036875210723805539438836380535887067,264537061606031335744268153004509730014,204715715834678618530095582416776860895,1520705618576899636024408867811401691915327575013594337,37191879002803437999333,280485769175758471172330756109041243367,307093723763662277548086504,354244615838900884223001227105633670378,217629080951426410447901931,167500901706355972364752476481194300652,346269247864191388985578384743951602926,871577492225659059372849992945,309095864752880692239943469881740239804130070615804605741506366153624921612734821365514968165242569567109722302584050,68633035704493316912038248550622872922631735356574540819522797686757843778693318192751565439205119222,34076755928820761651832582408606967,119644637841643720801884393238174110969,35537307324328882912408855878767866,4460508412449091100293974130459481088507090172,39674790119581311752153971198858493,4697647407375356665817070286572947318439969226423222357918981680434511807188010939616687912160994186418984191,32535451273410120687019319627945220,2204199759058793738745883772349133978901294652017615067470961569683520835352147051254070646022,22717170368644487545956448610817287,44715231907040337171724,55635704398676391728400,204715715329588201726507997629461959953,35537218124944732582975341588059411,2052663662457508831772698555000228262548758,38032207385336189623148836982663955345530734099703492385608094820553544601807445066002937258167368121382926292250,36601366995458328401181,30505982130226771093697846395573534,3564770762747266403949540766338728653936384549442167533726530862471556707736098080,1625679551879421697057032158461117488100505978396508613142175797687066323505211265383584503073,8037328555427570367833330994652638419358905468761015702312932589406362548375699861530013270059062639995655459,204715715834702797636837746145349113124,319035247015451934377179498607323125029,1227488942815050778500601252187744478396712210115531323091790409474642967456650416611457997030645087868200,30506011848043777960028201499235625,164838389539899928650383821837029545260,329669314529122173022097551713954698542,22717170344465528053488332883367215,231767867762266529312579312511668367993881573562775706813894952965111937684502039067366705,40891873363220765053507331081671986,68633035680048885195957712938406162125612923756048959796010536884489739541900314214794217310690743603,37731557252204759251901074700421740597485206578953386515269542720285972648605342744985368181486942089211145622837,33103358710874244175527688758629687,2249013555891679613070505239769697337701146818406657426737358209873028908963173604529619342649,18423927198008544780119919189001423317165108643215637176933251277813021997711104723333610367096123,265862476033328148629048984453708780861,2204199759180284672253494608185697084442481214121965626021563371110980010491431212054393394495,2613538739339776394350457057030856751715649,562241828357710062397935493156839340112338539197644368607562987463345420966371101488495879040882218374467,68633035680048885195957712938406162125612923829620719109737035507847780533107183177132226402861978948,8378056113287217431147181755176531815889276843110054547554364643677300350677145798211764478285125,4040896234435188279295571400007,2269382920401349054439985999002929242446582840648661343551948163957349360035222010562720830793,68633035688197029101310485004496989754869633248504769756558487625193977873093468578607846895276004683,41378641286560870842098582277297484,218009618266481635195227166917913646413,37731428802841881376946224349341360025090518744589364962321428187317978378082636953472816421381731105401723163983,334986226591500880541125431511255586128,319035247015451933934385583244255958353,30992789678530975436446945351538002,338973910638286424698899137072767669587,380176407275923842260080016913644009504578146004178263,2485967374648880936816183350619,30506011845625926573002721305826652,30992779767755925355850484384503134,319035490404372015228848794768568751455,30992779767755925229732102632084835,200729086473202137731848230794066072932,319035490404372015081094682800634729829,24989711368122979023220606944548200,30506011840787713942842038577436009,30830530399283615249887734573733226,30830530399284353119650682955797867,249910522426246831590897836140957570412,24826887607559927467199165157152110,329669071140206928759258548984677406063,4179574539400897930092743857522,284475319233955035121999848555284927859,329669071140206931710809658372243592564,49620220220451736307298611705989657020593115161125062211016069,281815159173344405303521543444453660038,2047267000283810651023372814909685486294408,2765983245878472100632389808238391688304011,40891873363220765341790485939492236,329669314529118549048597859022709200269,1393956766030548562753813216305603991573903,1377623212093557549663819714637351875253648,329669071140214186298528804108712285585,281815159173355286669023840620934075794,2613538739664294948008883855871606810219923,11240909647793338245559957897831933917141210516,329669314529129430118718006656287380885,319035409274728763590578918982352377239,30992789678529794718725444279932312,319035490404374433523083748017005663641,38944752108731390824156412240729498,18056788124945741787605161852771539552076037202953322990585244747169703120582186466249465395680668,329669314647975301553089130066223830430,204715715923878002532761015540516001184,281815159004974888111430989679873496481,4991682551232749009157282829730,40891804034951787901631410703734180,329668097535028354859142040314178966951,1312285674574945972795455191336785537668521,1622633153572501018577571630902482735044010,204715715923871957903662942390883849644,204715715923878002532761015536757380525,11419293828651481990223999083691104936879986096,30506011840789780032247877854729650,281815159004974887520666802760361186740,184166245466987527707668448957139101836551691113909,2249014550538152432643789577494140298444426956678265664984956659569317223946940458790105388471,258732558926418998664631736,2991036027539935419265994397113,291120890849837898482719613321364575675,36672854840491326993900825301063100,41216362200273177183299364752070077,30506011840789780032221487159350718,41216391921714895509150747980109248,24502408681282565147809607997396417,40891843652658051551169823358326211,284475318926945905379225527187504764357,23853213104340875800282311227020742,319035490681676628510171963126449182152,301058098604305900089644489,37731428802841881376946224349766326267719515279765164338134013951107578325641979763826040624930226964954622727642,68633302796594367638048154940149360941131118936454896557665344760514913988902719108846106236829570550,455984360235158823455122682131554773158529275216378199847549619535184604698111]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 118780275375216895302825165899660432941504905567032757324308731956538300861718816684027228277064356135049097860134571660200130264613162265778760249438931389462821673152028154620266835787664716086815497718984743548918097338824553442063681731674769705354112231819915199228249198871785219179429937235911487647841270819613172375126707951414633049630745207411830115306615207119798886648393868850452868487563689850781969822180275713610053360740513656432002656123323045479242395770462731795261968680508686204943362947909499885129466448905203120114541161280310474663963668980816792087682112015935171001021508968766270189380952516532741177072346440739679514551275834961550164241872965773477044996980952716435546984590524062400536732712929027153687839768526890080281573039979597918935341335616673821469804687095067150988912117451884407137541679023492251165620856741426950027185731582558396576033112134431730593719287763005552556099569931275197917864396718689833341833086083194488717523752451517526076260598764386622325099726191771789716573006026016250469967121058664640045680661966570329542152347471072688494106170863439505617554505085551586602169181511184971396572873498168008524608001981309513455284111117949500016998267734005828865514941897227659711555175178717164353823330058174888579823861581114546088022525174600228820152518800962656108867134807949396893697851192649799956375436168112284609555855088013997777496201471125920815798790469298875768472126923864402842725084054813877220500482975460839975731935717431050974520664439146013539567332008191621591811640080985710319696046380583642351479455319698123419982287672528223380930341265875833490091541410170636751750818875105101431872646674659729963080130895069456283517623839404353324003114470689569424777213079430894621795471631963617438575323417627002217198415531467607066323624424921662942036330386887330906550891955053153438358262000533861096919404535615265487292044649247702734066851033327899363821374952281337281006596495169386556566356435260813288835604495078932362166669246206441898150524621792381037010338264174635296810504323313339918703518991934306714225142310454893526718017692180910168293472658703596508561844604401845744608388048464886191575355102391640528040345733053376147821609732668514588751201997041621940528839930267954201307751728210556140083262692672859240004689735657095508219378139534678742148813303670433355037259900277351735992424951760024670379969871967519984189678140571552829876842908466190362077622020980176888833530652663272576912426190064341425919821469810329036303141743252042808683276747060294632394367578665045659118764172652701411319516279357063172868394312242167309954540483792993930410172894748912837691897036804696520366930771007051009337967154703897282426493034520591528735960884106536075961492331482731841146811571843947110605112157331461466465138820069917854490162189427800752398833877724223530551727097877678326942984774486646964154057497428440354815153411827912257208532943068497205532610294965830514291334743546844668064006229951972505710218471897556002101760118807253220487941983983393467255576436077949224412133847802399739201784800915962085612756871630469159718224564202009070100764081500297990296028390822819219835974459046884162550786594063862419076480239155043742980979831364828535879908903449500295628998859800029943674351641863277420171584156154832900147623631435404585786245517495799304309599097227002380209919078593156187609324542560291312203878935217643701125085155145559304606079319699785066806674049499228307814030682215335955401903877519091200341255594063488367232217860842463862774471151396781472901564892608956021925647191216298984401112304479199019617051137263216012230020050098581716217984991632914078096482716544428082590210859807304025521967362104104783415265318426996042759723147792264190174731410038369384140114412894629527031050773956927600168768540117299411036628769440867803470660610216982741000175439340131930281316634872799628896108646)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24907452666731128339593557740459534,324943386143258803655544170696436461086421891904183803830218927185611131823877067199242245855226793201993338232617991497541228057,3387273555357886358414428935764,337644682622688422830533511101596702293,12359480849659569071463988333881177217119441423316944950873,319035409512424132498784145951800956694,102052336142539954041908563716643762164408726757334972428719896,34401264526974473574284728154101596,1022711928802124654851775722693941879628104114728265771473747962911143831723303763540113987453,329669233399483758267625693162247821182,291120891097433160043116058959354206080,319032975336058723818460623923826431874,265865153628345960063431576791345010564,25802931527030580507045581027491420261446518804848814150088006994011436406541965072263,3742627411815784080120145799312073280399007245888591440091137711507711274863040393,573443287033120517431204013062733872489708359691939502195449725741692611335645104356881712237722452105098,218340140379171528503892751251265304628877560016159823082373537748026735610321944418195340,372869223916712185822030097051166971789,271180036964467627318528025610684569486,40242836246230733434821234062301071,36672854840491327065965033857062800,18290428008263487899970230332365826310002439610568346378811561177324133264849814688957175236663186,38944762012252738395109109116442516,36601582976923270944662,3387146614605033941402294884248,2613538738690739287034784303171655326242714,2330412510569005162818942838281762324748187,218009618266494932641373158293383518109,2613538739664205798187149689023070748481440,1959753451998440450466703392560120885713001531566189457404153601094535951177160367181258037157,265863855316467392913848112689118091174,319035490404372015081022607610384226221,766340221607835543592139177451910310821102751801874353,311559842919046693153458107016109788006442207653094537014569313054405648715648771579463952954893402617498008512108466,30506011840787713942824443169249204,281815159173344406336665323354186848181,14605058330278774511948778470381494,22717170368644487167647482841929659,1383068395146485173266904384701846879934398,204715715834672573900997500470514849728,319035409433195970132075746549423937473,319035490404367178935094348918694090692,2853011780385303424781479387309118018885573,1197407569992621785689112292567490223501408153194993607,265862475864997320162473371773761492937,2177945402285968913879522750578829927389130,30506001937267399695828636403013579,319035247015451933934385583242376910796,319035490642062546810263893361898297293,30505982130226771093715440998553550,30505982130226771093715440998062031,319035409274727554664507030204398442448,4549711394572603867728902718383357571207632850,32453885830529675334184139907143635,4605885061735151045267864390963929897731504373623585700495858570841717969760762926536201573812355119907870677,281815159094116241756185470338390562774,27747505066844585657968791237892055,502413310414428463275318561828137517564115163218273973916617625251411622365864613797627143609265752694942975027320793,502413310414428463275552189488739471786533706331706242710811080983142569738067506281249928424947169905344624877639643,2773088454958636920009558071261,30506011840789337310394512240809951,22717170371062338806867940534884320,2308629782568754278572844745501408327112673,24989711416489013981043327020701666,204715715884220399208252957141313918947,571203542291130122520065801506550193177279266601235566252975500270733829892513270507414102327713392498660,22717170354137377494408116400953317,696978714186151233517554202425810890266602,3774540646489700454881276798432494819502846387959027299866612064163819,301051014189938840847194092,284473939723092858836524129850534270957,291121621571191648023484479724003727342,4199315081582879372452476131313,343611360027678467343618696126251767795,4654951976229946071430495672309,1715309134838139084852843768751130127186770587717809808170165977458659100694798080455653988342,4040869635853421361221945825273,33103121008251486048833949443692538,1355845140935334121741234595767021418780667,329669314667782341886561420658827859964,329669314667782341886543375465671301118,33103358692740356881308251138037759]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1563307744450637613643748895219118660950219201749926171656992892273363537066131227293231169297402929149639310785837455567654968318239399529318406912549891758800961872197951507870813931974114196835958663887275397115010754798589873206880693897188935756477144040383091165119034299620692157476668933102566881637452379594088214348422436208912967972816210641522963356351978965019925079299994287060687866622837628982648108828636457427738172520480637433364017872614621080664688341767160885873475163086206946064027614376288422365353739374890510317130503886805365053908726423998338991114250184726775123328717282311066801535567574650258605887857626862989123492203411283583437113175980709690744939976753415195380574617453431018261920539335193520146213727994326499841577910599865484261427420480157844699527965716720514929769586874881304355696275150968093108791519745626482023452619696379429039172938153666807575524990775588918292026085316501548712733848905833466834677648914106408284599273855734966441960691955098325742426488760095633232230742649325475909339244278930121699531565411959682253595271364683313368501376848713896960098021115825678432973720802323213293846978866377210596912882727077615942182561005463856608155795332217082599388489955955101255125405145266963485174736022398620503462778823504469421149549439542870368155674168251283083055733386804516297195352602174747844216814243505933801762101674445094465434787923326728010782606151509188941422940921222580451847912877583483621600089238561772015915918528499638648261205180024239749644936202390481345087096231901757758452815222572247431430120510508753554862493506618311746392708057186683567219769606192043854583363450813715459551899711785940435518028377283880025540150688741979054141595255252906358576639507925302154373856226340931644084775956668284771708118184941708752838229123573772274342999502578197987537237085833445261755536246121582161105464203080973076431842672310728416588080774750946535757294711238769929491351685168772435336311714758665730174269346687718155932155579089591748120263848653120461992966348140286244245662770012404134800844839863245274963871942709150812391987627658310846763675005830865239040488319754667501128032736647604870913878902086365686037996620060507450839270953051574016427428543137501564783953887930593928491625715077097649477947500475612811620284462381064609529388758333101485275041209118885601751467546120633210826301985792187868466527145711263911366560627799586806033026604450122038547054331323523632980406601477729182805732180512922261998855884960444250627954118831972762497716100714496033095102100455198632586366033086408269182469513985329770304535050491589843452670481391699905265325167604634179218633858272368911852081662106623858443877875317924579390734070155376482236234171452724089506265258224461726948381648497840276945222586897552224878815199546160579018980798456975892789093056585939160631985789351396185081734145316492077724724264092811443491686232014002195820966677278692020400684814190840855792611306885040088834230786601319775112518887209121019987291161624213199471998913710233925822308482030682060884303170937916523123867015129)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4040937340422406845862823630848,30505982130228837183121280275847169,319035490642062547843209503895595259908,41216362200273177273371357299480636,1125550652952028440657891367121053735127580890591172730,38944762012252443229196128323901588,38944752108731390950257203954587798,265862476152207871757274776168365725847,319035490681676628067450105356346202266,281815889647110148019399266098050504878,265862476152207871757274762973417052335,40891873370475058345429382498850993,1022711928802124654851886393279947046676424840951662894605335294903946568370581713618982771051,562241828658164721261357896606300258911394665745223662985409014945248115316087019316989678421465216063852,319035490404374432932787937660447496557,4991683760158784831758849022321,5031294213900534324130001361266,30506011840789484884316310222444916,33103031893494947555998623135734133,33103021987556781633727165593327990,11062487347334487942603347811156493484757686647,30506011840789780320482652052035961,40242806535670677038394628600502650,1484744640039488757422590916850152210626010859584821627,22717497184816186835749546953447804,40891873363220765341737707232860542,40242826342710419710403518674770303,40891873363220617479581129684785536,33103031866892675971851859368384898,112548115542702290834021374854854236367631377766790,2177945402286038239729172541724987471960455,2177945403665479785727509642845373094959498,309095864752880691693097279431742807615858249662273768969511232536644783352002162596563027046601341113818668826368395,5458375943586421132,6791441433288087949,3149771914920725159551462356067591192190264924400511752209114881387196051106568590,3216468158321877628601746708868539085788556499545530442469028405933175526604151183,28291976045198550860595477737395897373441396067458792589607762007878721546465258772882,215853524204576716228150961841231119668263268678149302873164597157827304730471703765326228,2060145019929749903983484869013,1663917155695621200561049803158,2337505251030745734092671031703,4991675295168948024369145944473,21905457970150020451226353882208666,22554891247294107817265478655646108,304412197618497440433306697062836148639,283144549685900096117675172342810352032,36835104198083304975548885372082593,18824324433768419273541642602256802,5051103673118555361937637218723,34238985495087704000528656751499684,3773458871183667386603192719781,3723874771756197643273661880742,3971612704273696372927163046311,3783298311493228867758369249704,24989711405600417246976269611571625,24989711416489013981043330779322794,38944732301690909958125396318755243,23853213104340875800282303710730668,38944613459448024149449728915937709,319035247015448307599648597125761079726,32454083905771664273469045863881135,5278658539781617894542712936880,5278660957928441062175480715697,5120262671966055852052971723186,5239046876671308893378708740531,5556140887739887628072771787188,5397684562711358952885683886517,5387812481848380719962680138166,5556114288125048972284382124471,5437269626206829298261298420152,5239044458524485725745940961721,5467009204911340248280034843066,33103031893494947573977835125316027,4605885061460609831171433650367544127604519446093769879966971401643772457581468513435591763703301975618722236,20446451717255293473953898838628797,8378056110303278012688462012820471102064050916222202371289160784137646063478817505805630379137470,250569294733582621066003219586406783423,41378641290187205579067108586396098,8378056114281863903968565064025511444686234527403175104822593302478219840794319302258346510784963,40891804032532165248837301326059972,30506011840789780032221489575270853,249910522485671579516185172468912069063,291120891097436786820574902846878325192,204715715834678619120391383975094032841,3723878398533854649948206537162,33103121008252814646752820758976971,40242826342711010006213877380422092,40242806535669791162333526314457549,27584988290024277386234661385181646,281815159173355286816489695824438401489,281815159173355286816561764410370300370,70000401249160219412988771125822005919153852501445485411884505623318248370307168917976819150759664083,85080409446551664247694226348910582228,149091008780065037605456717042326952270141921434069,3683341862126278188063277454987625071578133013739783471302935428495659752487393753,3416556888523501673807369905527608131884198969070147611756025154941427901796981210,3253521626877360470650981958635375557626794830660925697588468876658286215263951323,3030625928657217708396455762396,24826798475877689269710310049159645,27422946905149826026989548906584542,38944692687610538143571344817658335,3723874771756449886634237401568,38944732301691795347797735627561441,18290411707001048425887067016048509112652533907789761482112943210060763050675393796407607234664930,40242806535670676552005861328296419,1520698310934886722276724148550368777266318410611956196,4842032544182038509449721643074348512960457922879113535791159994487016670968046906479635737710422827988251918654155266533,56245038603079082110803134756218856797307037154313600128621030,24016007217213620471101816301689320,27747505066844438047974196712282601,34239015205649089553432651736652267,215853524226808797361715671362556748789931346985977139928967585453403160859991024656194028,2613538737392645261733671389052576612751853,319035490404370806155329021205692815854,271180442929595319999638632265054624240,265862232476071193796244296718256445937,562241828825091671378063678603933954937894520967427908101364764784345738636340857325964856178213923592690,2613538738690739279781081811531290601593331,43484089617517743236688503462456181189098715847157,186107578291811276926149517202466019830,1524593283962696147012301603716624644577783,196739374185509425570602017444075936248,571203542291073099936255847785486693255336072887707606247316682473393013039959400752555621918486116702713,23853123972658047252902515537189370,45600675622578395650558,4734152332860045432391905286655]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4437973681335488939895030487604666047457868018823729785508116427353318970412134252029887765262952064646662533602262447497235212288904422681322383246398357708563439329253939550406302987048306162803120956173665913686361856458578621781305711529508118439155018770025921441265537730233846545216773278770462877640671740043247361948159135291211482846982800101523891724105830614728526591389313347866942781913270006796546579328757850156636704190051240346282740618335998970280068869087914886874228538673649771805633329679737053997607980513820729068311441552167511964776973682243128941202278306797419807002393355316660278386699018743588341819771624694038467380067996453076771189233478424597358664424216224516538224324763125512713713732960343739991693184016467245719927184339290105143939349503249805734519032648090190116927636277436464249081927190271506503882381369453102688411288896396919754962045298670896169850678303042945886218866386650644206374137125904097455165858970510637742289390598337867164764987333971813697353085130454381004527611970097187695506439237786616469905160108238674550252406608228577896831310139548279168238020594826486695223168737381988099346177447081200607952722293432557791535825739836724898557313604768763844920095738684326807694618207877308948051981708014757437977204363664710795507556875089915042525805392750836018043009480239524028818586547481372540432499905849944153634902784448762193111532164656465479200939951351931275735678024312389472244409538972192674994035531290778681494348804124555808460701117738952561736111523873798483391218479893667953319831457700570900895622146746458270313130756524564875362678551158109354461611854196550314673957780024029317726544110108320665066069975111763483592926153857424786094849070144987253804030528129613409081492094404006749448011322791427871892049916335794500382972103181994920704737790637063027982870903671708950706014958051541146800745044977981271252498774081170867742901349128292569022943370056874269306055578903502000483470914340350013804827094301798046078915948576352959476324530660088880616147450583911754421812905225990917174644083643060696105771570433323391759525483233113186870438870828332010767027233720925209179852579889335255180544300781317882015789714660542448981423361300729999044012016464941240500653554283980475214427166569894058186405162021407833182619004565569899392772839193883168825454312081550753399722783104263719560753201951439540721429467631260192934167232946379463042587566685146963705193350685891787937557732936648595239353539804370463699974633353800786540972085117063391345481755294634525282802390837310127367566105813616341172119543809527440252902342090839751389896155000586407801986903446307089212266698490519832982396208856331078402095464730601072310720353479185380882991979743821954693218090488729120462178866825554453432446781809270026746252469276939009781519369034105580388415666501086195800348723669944737106243818219048271040597288935278653370213486983220907567357209236894891057557621826612062565496699854043865179071969462291710826530563788947527214694984169785637042227327997917833438495589049914653095030331845244208286404734757939941742201661338768717476509394395486326905412971575252664513234629457754811207352354507499069441322241143522925470829569646097277952606892722298523136463086877320634735638103372704734838626021324485113734127716532521101436293161938050848979828327643646986274735240)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [281815159173355286816489700222483831297,41378641290187648300924877615634946,41378651200961074725771479485225476,303082807343625028236126541080311372293,30505982130228837165106881766365702,1311156243273427170388779330397614541892891046219291145,30505982130226771129770626296584716,38944613459446990969652016743193102,319035247173919140475882410811327519248,3723877189607530627757351016977,249910522426229902497010236862789360146,265865153390682024259572017104729676310,40891873363220765503867293818198551,32453885800301659398955601280637464,27747594227541633876099684167784985,265862475864997320162473371774298364443,2049383034956994803000868861650268145599211404279023353274493011152777633855985300269731158556,204715715884220399946194777687492008478,265862476152228424824644020745326303776,319034922496905530538442114549614123554,4035074530224635266936301913644316526482244348807888890410309423826611620488401738987326171620238650445386437647296633382,227307561448168514603252426434398558759,348268039597815355338288729511734614568,36835223056044292726752563427383849,38944692687609505252004010407238187,41216391921714895419089750548453934,41216391921713271979514879836822063,18056788124946166753847790849306715351451849788717112590532804089980056344785734962109018295245360,18423919049864639442173764863824336614099020180558609473071508856845692756266664944888571866126898,22718210291474945911071304816269876,24016680692862766306410236666452535,1951605308093117327509714648309994981226268721715957198872727266374353570522503385191908121144,38944732301690909904082197569083962,186107578301714797240936969157531146811,186107578301714797240432559398437689916,319034273459790960130052846059988720192,186107578301717215092071784258740656708,3723877189607836876930057804366,319035247173919140771102373584718273105,3114405128404368115794575498863585692045426717101557881427,204715715884220399946194777683734075990,33103031893494947555978831926139485,37930847710032937622111,30992789678530975148183583850994272,265862476033365626952860601651388750433,36835302284206806991090156971334244,329669314529127012709926773347981990502,2504635087292190342452736448408576963517037,2613538739664493036551565748306027259894383,30173936534538470916614368911528358767337228356073257679424788461291464083220485118579,18423919049864639442173764863891741418687007331319827780121828439666333916941609393780188732988021,37930847710032400751225,35569087902284641606267,2814902813908429049165974065099229397883521,319035490404372014933574755810274187907,59179767377545468844679,26612502229795121375705987180403339,181247613132942776000294778835436436262415689063054,175401249777137180528676739636844201035943677794960,319035247015450725451359883978148420241,2931641506007522030163795942040,38944752108731390896214008426142364,204715715923878001794891252592133413533,249910522485676416695203154688720542373,37322139552742917549580387076151976,38944732301690467236267626215774898,32291963299983678378700678363191988,34319877384939780754012693474679478,119640662023895953254999612988462471869,200722352237824198404741655111963613889,83086567492511345271116615760311261890,34400789148326948359630810229414595,4642603440592930092195424053324567494489055587055963729232031402500864458338401287911267244720034691500481224,274537787584433543756521854449519974302247652209415105339222710676712518113618376490752714,4763865307964085941245887322832,42919559551131064414573976260713172,24502408643805864739756103581506261,319035409433195969984249504415658023638,16054300278771224318448869322851258896379438364347402669100906092644990705946722308976718998149849,3723874771756197649870732565210,4040908328268771496990140013275,319035490701483669581459832709722315486,201698645310836109923074713529610472865379345111776,167497332071614554076768501463313849058,204715715884220399946068659301981493988,2765983246040800711775504803677992992512741,3347538578714851589891679165158,41657212701525202591721781948902087806762776369896,1269210413613293053614485319445449462707877897719913193,220051064661213823012379372,329669233399487385192874699813278980845,40323965826610702885337185511283438,346278497385772159584646835894950730479,3733778287938067680007212079860,32536709032571321818201923099073272,249915309896980433609296262379100740351,239227716308389805915653755981968350307116821994289331201269058786643126202263972889500423,38944732301689286518546119238097674,319034273459787331876746389884643580684,2945653665003042101881496248761470667528976,329669071140206928759258548982798359313,18056788124946166753847790849306715351452045948146343424306673958399531584361238160716657796324114,303082807363433277790512233510804232980,40242826342710419728417925237316375,4605885064742620718505739172604302664573687596904092577201248351309641797277127532138540956119267016956189464,33103121026386701940972257842305817,101243374644417911974773002724885033430912794861239999359163165,2384868324317345400682418509601883326978848,319035247253147302252349043048648284962,2466257062254640954353794095908,319035490642062548138483509866661944101,319034922496897067024669129619146808102,204715715923834481203200828100095810343,204715715834702798374779566687769107241,204715715834702798374653448307358866218,329669314529125799799556395602015689521,41378641290187648300942469801417526,5350289552529529655,265862476152207871757418897955121961786,29202602088425606381154637958312782690682294067750330349259109083570320277215717628732,1089462195056347209331055369023,147921208319555516724061485897131362056662009480519236229168836340551139077037224782828514398863629120,247184888090939153748904910124847449243677017148049425933692103324885784425091872657513281,7063966806840012286771105485233333423582390656615651495130644424694601,359576863383890665794647245082156145484,4605885062281963653124850636223967732801662562309015738246390080396813927551471468408532621791794604997614413,8029183033558495874372823995046253239363443540,329669314608361218967845494937888496470,174606785586916585773587567123673919633760621910367857842813793939639813380954,484801835092601605047032667,59180181741680965491549,14604998889814075699859311856720735,40891873363220027454017541120990048,307103760197579040463297378,329668097554835395487708124712564956004,37731483849050323958872520334572763537107318390965716209556067440494611545217262251490867768684121066183768677238,5926750304832953208,37731428802841881310192538993132666945295196491976778438661039127277600941554397950450033677955111951094700841849,373555047669622945851860222816623304046009183432728557936474954621,56249648666955820897957345071326153670418166626716090779147135,21410093013800923865955052147846869431273266048,30506011840787714231105397662063489,22717170368645815765566354157214594,460759356236423840652011501259381715320174253231333663155507272579,40242687682544654317584150162840453,249910522485671580254054933220418427783,5566462334643313544,5062059176377817993,4179567285845836127128009153418,1980829805753255082056273206155,16876876382452667138984182544866188,1980829805753110966868197350285,1980829805753255110659413220238,1663917155695621229155599883151,3723874771755855343313703181201,38944692687610242995666165464832914,3723874771756449844852794629011,4040908326202736129948345113492,38944752108731538506195392974035861,38944692687609210050055631767870358,3258475814840949192245157043095,34401432907374064076706435740998552,3367337155829644667368828476313,20609424062054540505995096306523034,2024938603241084730534548172316897583335579130113515319002086159831325429517977881170428828571,562241828825091680330549852411683037489393199477688017045578653984310970153533999384081079991640858827679,26612502206824350103314315780201376,150928811614239116947793698564363391243596534282135003780529654638914761131155513171033536781003266977,250575704163212074376734539846481189794,2308742106228868364888630174505692302678948,3836087548218650282398639882063341286376709031,4460688090844070432732679733472560078001380264,69726994908585220034187719910467552878085847973771665106406694896882850244924864981274230050416761770,185632118034043789340420428289397000589584580484012,137396319940433159259996504775519254776316026461101,188904171772109830890091306811947667662236863798193,128516533759321665951898290313799504685270799826057070496925216884693494753427037260118814425034005426,4991680133381307973466909809591,5308116408388396391197326049801672333778328504,16588297037752423025270817133233157687059351985417348607855208062455902678752753015685765067709369,68633035753398592071605483237266059708620049816192288440510699473133175143250099188092903325597965242,135891329333267850819385907179800679869055882203728341249423787287710709513666530314274785332247501755,4416015821714851840999974404619565008827816892,70000401249183098406843010333858682723686412584855188480225985663829776280826926638580936658049833917,1197407569992621796988929599237979603446725781605587902,14675502033579354034279501159290818088893782975,1236470341237230963119227395339247233342124967809982012579264181699013952120838668069493105746586412522432,1017792675730021797073118474084928794442557430872316865,1436887037817457748089497014806745706922935294725462978,45599932365127789015113333060885676920059438622039628484549571,61329749806451247978437033155383904282202395589316089287662367060917153693996500355014642335702374348581365095364,281815159004974887521045105129060309957,40242687674079221885013173457951686,8378056120748948026723410504010615363695599923866977286635006817224398479845721747629237053430755,1677031144118023967525374779013491276749796,68302910255762133496880847923150955270373274183464876119333863,1137532036595070416543007508836570857786498855696997353,30830530399282434370021247847930858,150108459044349470913191007160519099195274300003503106319408628523701369577565454959390794630375676910,40080557159942745637151869047774191,24097998596086336277165312290069491,337644439194155470975735259466219035636,2069001871613459167548862754852994719325174,329669314529093158359488726065778826231,18056804426209638359708274833253531547467768803435587482098603501468577982342557128798413758405625,30992789678528761538912330890845179,11419337380805465402619957497878493444480015357,829430722539901513452981458079267947305426108005108993637360802814,5268823940784009926387810212863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7680247255929406824403562253711493999328533274346166185148505790840230753242868287979547568440446698408704313285390291425556546290227292249419678189241626426199149492148413604889428600114979055589046424104750807122747047597956852475187930995541116803773307248477455888792608954180663854107640333416816809729566287253181647071699318427491222082619700200999514571223171828490479077140362587193721905765434784659619374916118024188802384163312497088667180647802057163568484710246049350323233235090797872575129939883901156717621401966019525234657561214111522254242822331334109111043952219403679291722657321438322222613243022585215425304697264488672292353908286617491376565199203811927147757720657132591638381187832802026866408573928732869327504041656599257926795737729592085179035485544785505864148332065702339313291065618000459960631991552253764595626426299498994213323128481759304209258694112353086850128626118296168931386645057873967794237155496984630412277875721241720317697069425235608238253750067397625620638915713979559451768415424872858517457812483812807609444370711254984141604383969316969412136096721876138165354561096557993212752353849055852380882822283424622203976575754583020145101086816187722244632912051913132347291288427138574012344296900578849303799481521429197664157281031482623712896631616153206566270130769248682950967551598246771755112604345078139212084007204908171248569202430780826796833769821863213603416875807706272224764899685926602809701122367177532090398890984331440465376238935551758031611044758450740954991774612794911515275394269895060292587799798567459854545730753056813262166295134666779802369397845048291635166782394155280474352743880893219008597492545778275368713952416928924235652603498645196932582010794736792216108112155740615060428415918875337025407461023450840866160433359013889579671306275611942103012440529239562184465066381490567688379398776023424749031654528486807247383689472991222493412762389661586453878148338086982359625397613952071125225264579790750895258675190071243827428385365785420744502667025294195877159411602752273958377357403076433988480894925513743654306683575976880555871843675903468878403798656347748527911997989703390709721923339497283977148331852032659367716047151743089275089056591076454898930328265050834127776154278371438258259078955265517179827427080653940483187609455342818513327956137545026581984313721193790440937980589342933787235458213188544069981972794846763708720493417520643981027596463673598873681938192887563019384340318086601323673187701709974751697549332210685624084163382433916662070697000370186718064033304827474500639835526154104554627773663247032957518653765445040907141004829445346986060523110451309800870198127245303389023689993052274570725889512497876203889873832136985832090246382739696882097407040227366855753521736227880873263587016086193944672949610896113061196890921090601608551371786675126643433663664784320055925914933431019044833973764036077748259885742520326722196622917820415056046664173871252231992580537573368916598418814359183897835374978699384480248898261811835018088528191966240777675001779453798581777936910889161966920734810008024871076164261061263408528379721871283314850648861673145743043806819868745375344056559529578080750395284906415195002965675403161759697501245832709665253281506779245865514947951524263455163000355820425122073711307188189247128493371908298140723180127179411012993572426961079613326613147949690485312585127556307886672810275251088058517331502315545502788305482166107065625001551089641248262586016288354221656119885906184727486152030399733491544530180179514926969851408804349836845696092316215054295340104939774183141714794736885686990844996198337936621117488633452467210578505285835892276677328618377246701538824095721674873204833544333994428264914436306245407982759412153079750619655141237139828224411904825685507522529210373258644961952484289351474585017705689083097132915850844030016785031050963706268369724678513433128464938315284281319430)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2783189040365074744137563282433,20428718652313273902855974498364496562000043010,196739374175572055333279691436420504580,364229241944110232648155351159344733191,329669314647975301553143210652663815177,21156323113378292925288090572809943815636577752364926483494739000944587321706943269088801734783106412399497404729091204586510,1393932171823616306071520066909807509707793,271056403438631529650571382202719585635044995496631568551769267044756597577540648804293651,329668097535019888836485723184371866645,30173936534538470916614368911724542144003497487276400109885015288439772419818321878038,30993730512961275047298244552399898,2047274315256538569139502211166646485163035,329669314529125799799340183236946435101,1110809931466820892305448839423762712534047,93547390278535245115858965852845037465185910529057,2613538739015257829811697809512890226449442,460610477334201814514506789,22717170344465528053488329662045222,1393964738801988583927386921689704653265959,2782973838729114427978846280744,24989711416489013981036729951427625,30506011845625926518959526314253354,329669314529125803341727607507075472428,30993968197449407847873415552146478,372869223916708558601705278007514504239,281815159004974888111431009471082798129,373554645935111881104291337326100218755358552881980112238266129461,24989711416489013981043330778799159,196745947043162869976695201307478465593,329668746621658108987289276138883914810,196739374155765014704803681229605182523,8028899880743055470200433690778947674007837759,346284257699108444012651162648282471489,330331413260606753860249995571616226373,646515073661757233320252772762666131489866792295230048404417850230360881922135176308844625420376103702121425829731402,61388733816034139914685613380726497188075050081357,24989711416483701318750098670001236,319035490404372013900430986895120407638,19554471383336483625744289860426839,24502240283960079206180949076450393,291379607488893421475077210,218009618266481634457357403974095051867,30506001942105611731507565879401564,33103358709665318896371405294935133,9817666803076539625506934676888917,2177945404639055260996973433078799273565612,329669314529122172579159477174830374318,37930847710024883609062,1022711928073675706884012940154916583101758543269097524032093382278859259632919558540459351541,5909901507174688844571645862353914040803756283155720543743]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 747281462406141486044514322821351743199975745220710663150921156925254893829515326664390471915728193618088689305355967370711048961067569179481831521689742033323896211375378725553177798901180637414465557374795402952758205132348705909656715732868878884161158319349856821454862862615968775810155295387427676301519462262355127860848285206168618166283346829274814917273432689817816443139169935598455164893295683380753957090141888739890553501056720289928759566468070892521622728504985423505724411389437642043873222647242215994681195433129604644044015335770210871263550321318455761694738880115151496848068094374975807889134108131172616539679088458127665359262940596640737744569540361757046702524518979775077443447309594325453497734746089719758157786514885307938379651073775663750954905519374849780605278919104461610535564435601932708365642266387968865417712180117193746869413015183087417914803173249275235161503304919068713555625991075151513676865885149103003913961701428978748190235569207477144043424199235798221065582389160906764493783650592064776678589394231486834578731047180019456397752467253128994427063146540547136718499322877242613870500479758298118191709735426202737852265231518136519013163687918350276885582049498686967483646376869858548354185169999891180249658192431938332486294114283379903841515453369330146227474232739820961942512871680687193548540517634344856677211634933894593645259289466051311410699629463004789656554861207482467103784258342967466099785384618742640907213871320162358847768416495819074775758796974114841818978783729963625466470894584020276329839102221070058176275589855521141205181172476056246784713515314486200994201719953415125763246782848288334435632123309440980520418914988232280153826619313215601715582064786131931925992257069507352419742762496075081470605530486042138487443461713443945450702489211043580302114926438187935569396961740623530381749453412905823163633748691612863729510210541626123546827780473756858613265012499845536261433515243623267084853632640828039258515649170646662075457024605272889911202435883216763237496266984827742632865110875697199083644207521277304416958200924763430669845029914658880794060279159925552028925955589869648931152717815130047468063873121607414379232083039392347475863253744262574981189169483790454049807634478737993394295289861269556907427495733626944484862029148237598095519151398387254867144885860444888017849471284657849170725252449406787847546833761259627392929089146934811228259527004890274213695291244817028373771905985525915887203934658280652032605349398506876076566168365128513205951551479628081066325571346895818674535053208555701066395039050651547951394512127993874215604424386496839543082105510508883592262916492858258207802968790612678648220154008430534404082622640843523952824939029400991776158436623135326694388332500879148782902180461614535380951458411375170456677309344424576209497602730866826167917134949963905336198613486506223039751902782230947322547140368531292639029289748080867802901162076856889031514468806054646075925766896416908544450121806670500987128893417370688381)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15239595281526413217728090570436249564395246247687551162571396958564160042834193391162,15239595275192597679932794270210348578682085988360383952230019295025699262468938899036,304684875919159957821857373,16588297037752423025270817133233157687059474597033239291978633436142660853099233011836939147943522,32454242386275208690027061110644325,22717170354138705876154205601963624,265865153430296107435435792142007017080,30173936534539354515397933587929380340420380209321989556494436564324525072329629769342,13551190471051832670712665903483017037101472284153064533619932191273206897430089443378650105257601,200933827104854329081938794130013706207849849584792295600492361115675803330728751773785730,303082807343625027203054713208815492739,33103031866897103244466148121747077,10128663332046335540530310983277198942584089468478276922977822830101581879812719424250967141374566921113443974,2052702877198403311497811784128642636947136,12775421639008126722222880832789723641106352980366383488706,1643327066067708482916371968787727666116579592425971561,16588297037752119483253692212695610563309207036540081283394693325197368934268980971322122594000772,33103021963376936535383138090884997,70522360638885307723306177148224248701215196815245,33103358707247467275141150144634766,73348596366744749088655,30600592598096061507264694002541004582528064491621261303471531513366714143730875604892,9318662443786816852317658082832045676132972660547504185253,135891329333265362806836485021903724380527475861630225100551613357332301175209160215590313069771857864,201709706496790793586146301589788744553091065454541,201928473577667567888063252297054665409156326604736044714680017131001223153860409651896270,508661259692140946813225673389491246496539306560335609119283368975332613892146234190593588286249983472162023614202134340263028068445866267064985395193342586669490511871]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 23560964141573335381544902685771782711568442427182512917626631003148317309270055430469111096590175832766424669763931189830501230787341219792899024736458309766012607527327551368618037980119061381291020163679630315485355334356755992825757060602543421481717571680372497422372509285635368484897530462686886792796688904127526676781042632840899678068649518973337525575049265555821307021390797341113881934861124196455211840906654465487091001824789622554473123003068398487645324335400383428142978014085557571522365090937669002270648961772014596943083662581584893765508685009880982879727874388098731877119301769903508893344492585026476043651571131105286274494513956540504837815199327199023029870332611830904428030677503000535072550993950528561585866478755740431998607875134136195646360752782923832151838946173188280179678068436033317130462707695470601080729962405262447736748756968240386634303526382515588892475348682880637747008758721820676750789310381511735799615759793831421586127142062750449280610674843529718071648516176257362318562225996819866380671499614238707254277162829988717816547715835178814109006487146422074991045428072830390772067226571634705631543207551894033190238722786431046395841132702900299525610831400461540837903262932065628764364281077917859989971436851310646487528198137986030004439222010536011290330461480997855675553644223073426675257877522317325329223494642598291598098741167256494091344606564099310482665565799192502473235554956638837249919599404084873119955769985890622584615208362350059512498695646176982629903466590230112625027188860644154150023831294589808587654607952537451490549908627103736798490275029843811726243916651504440318517182567113128173667967178307122786001811045880445239869966211455692465019006738571223009025592715941751531364279937466286704797279714016397134383165460423425130284663831439185081438574372683007756440717953024790918210903982997325902674738225786961331595042233325332357188227077036874138719677427427324400946177600392064383312985639235795865081348884165766456209667175095616717524188703157831717810576321093117772989375291973836709092514798744655765622612816294271867937839128575370287369560808965584731559302989888236568430720043268463276875782579736688775619816228855460358890059613158975917900800800496448502555003655721798323306994373128835913361113720077932791628171831548849155152632181974384384388626778244883326660401524209788457656525573677554100092015121384801476962747664434103180752195046885621834917689646638363409900610223879844934996134570763894898350989620086630731948913658457066575927513014701941365589764250146148464249967003711821379951318329269104817490851370108988147337808865543984516258011406838164087144937533284083608781038386383617943254941220413578187385098929420766672366533645253927498600270253147099328959387745650312800762547400780430760995157459063094277153819161461269088071261971430477667533)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [265862475864986437616127232476241698846,2024938603241225522858116725182569648841455933788955713942978321477017399063067123890379661343,562241829192214443176970113843298665109092724231456613427155966170758454918292380490936021985939469901856,24826847993479260684921306014130209,319035490562834385329197367881184059427,11770978615627803129438920995068219373981484655440405995557,2024938603241225522858116725182566836503713065014433234261095342674148603809380885663720775718,40242806535670676606049064372936743,2931723717389609693915447042088,196739374185455023465907413967616253993,186107578301690616362857020981805948973,2177945402286018432688543975636191039463470,1365044001117487929582151065568485915669247294114635824,17886569787365322013322498327021808846188421174,33103121025177776121423600707838018,303084186705946492017031811689645088835,59181496882960028672068,21410109347354536209678390002103266839872151622,369546153927247477845391475772064571471,329669314608361220296425406007764066386,59181731197670045622355,39593719908333662588642293865259274,319034273459795795980652983019463778656,1666098242473152462940372425421932816605537,366887698529894910471126192287478489443,1633827695785004194294575153007970648857618264484062390210242691045851085378954130382934614473,369546153927249896139770577201442857419,32535451272199866395522819577618893,913925499129179987129093730387101305131919222328593501783598455204288593902808149862454036036562603581951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1075474831950677743886602954738598203549709870482798599380973309594702680165666590424467321990771164167856173792291880215195926493808222180841732832635401779853685893730740735026242121539533967093353357894368446834898208633566185359837926476416081867677098073475342970221701963432458393430087546428472246713055915122847925068702440401822870864276371309837904023925919590364459182366350701239832432477963188159658152361069080024958937352695580137379963390427288765490456108063697586564193798496021164436311875512697726611665505401995742920647310360145500932925947269420380505771376430021197352342608598078384326912043602639582819903872360465576076270741021234144837804779974515263139869213607254099064675453127005681623702823168418797046569534517323372215741864148065934138462038740830669602900049174666609681481702324760466970874962184196655511780776063330977446870618859250817857056968693776352646396397810201205472366883079772569321505506526781239720230912533973474023005043075411589579705297797732590360871377102822913214460410150004578054420756626860002598180553006995063497653222847858222579291779256280271729112529830297936671814535876334023642036228453334472434552030131656176512297596955097331201169514438647059636894331359785033323286229088558899250264412675638024244300020699883011053044298542824260200873963173816213290863140105831059683620628519253031373280820686163483478193212994817744820976852688892680356858196908655294897060746703273671397254705419759700995583185557612070752159519741476117693761228168744978498751595597283654491597074003978284625208893618393082329732240563083629078093679183541047540105967976889395681656282519990767291306759093731989526498203378144961053161205487903666613734892782891548989571256276971924911352779130225290354049574556736307859029998488013162272665979986355758235538130312081498171001803203749199087909451177550082604194211635672537343900505773811605001619859081921781759353233145172067486290034852731972025401731999435936187194282061291161143488024806797965701041375661085955128845698377867529472911721120778645885603081730307294419633783154339176262730742637278171635488018141283952871391554950249816868314245645842364469595201481548565403100856001543756830021616898561475702414073172214582396728401589912590150615873307432157609854145590200777849038707951369649091300858601321528402293539808391904978456678899886904740188417745056140375242949668696583080277313943528686830311441964290516085641802137899020304890720790030157990352783805878778188410723375720401680354891488298449109136666626730138800245326490902060354004243772696448294376724395682846360687557603110581692086373117931660184447417703446904853913548660733811736452867698481324292351133682024940018439399828273855982179510507334464927656796599836605016204662235613398914582767389884856071582526288868214913044187588442723062604968671297543582917831948022481616287441559261023832)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [200933827104846185352479486017357293713211310053881585748211156434874185054983624126374406,329669314529122172579303636350887535122,199441857395630394811349505982418292096877229149792952941856015124079913471499197938246163,250568402248135314090927099593929892374,266530741340423423024935773816681144858,2814896166713576636550086535066603968602651,266530903649228738422095645185261478431,493800885545141446586150711122117612406284729700638137150523026768007937478472139591525052228721603952640373192499749,266540720394752939202307459908525367846,319035490562834385624309244263517921833,1633829685685196945475229032644250838490430306880996687239593629704509754819407501373599130161,1200348478580439142956759055066131435177825021041091174,3971619957828740174686186480233,704335413445269385480896991071701911353748679227228547414304760429,319035490404367177754430598042698654333,9560200437721267101041801399468363445845974244862529292449502508890342890393561130819879011446150382147969667,32535372024694096295482384353600134,3971619958861703762225596670601,271466602451650271895523339652913931091989911128968651221084291620731968881544499203403409513763219257765150123082413605159805593,59181496953337362784966,186107578301714797240720796375417266929,24345929857862167302639547867458823620493159692165570992738999335107812216714004275957,366887697935680064541536911269021917955,75733821493472751842894372146860456174173504982533159012901636,329669314529118546244638725419421934366,13203397002670819795104000713520254545654194976,6866412190788766011679204807773145322319960300709514158895,506876873449067752930530582334453857057880210844989185778142782258,334985658654325046490326663698078278455,109644387426211776237719455996826547948578114108726186139753114309708525078129736295282666236067455811,3774710133860839050168366641381460071155669482233006090967290459824964,329668746621658106478532082114384896840,24345929857864044577660685848337083088449310522104045978082408540393723977205344117578,493794121687459091162692652764005433285188288920679516869301947181596238286862359938169383762735592570393967810683737,32535372024693801129562806491292574,24345929857862167302639547867802132553200651333329605538286042621714652333581611312048,38944613459447729001544549563114426,362783177541125938361511111336654143292897559521028611108412456114775670531030,1633827695785004194294575153007966229581825147119599341477356193637916527806845123562729219032,319034922496897066876842902878543684569,144371932152162657762944808149416451372662720366731855439069320179694131030213484950708591487099184091,199441857395630394811349505982417752634497581821546921382179034685173120107092285342196700,59181496953337362785245,146526913889213761026342159590909847879372836479966,181244089620647254530402479257503754628703964373985,7358385772752244004790149403921345771574386225510556449338821035729468058472789858303702045117882394235479010,3763488853013401885057635492835,146526913900098145605731018747100771460762824090602,7358388012496986182597842013279623455107364774149991536752691638450485367070015807632644263728999442535261171,32535282863992767657970904184660986,60279896250386382887273502958172181899716542816111606712318526423369364800497262515579611578988528014567462249470,30506011840789485172546683957715967]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 563714570037389081712195786255587278496891808358078963359272956073824384762760126931947138033643266673116922571143514533371996711203119141778088887543788787649584981663386385130954728604203696520446275919691416752919871509107978538363758002200262608419966381533471369314731266698330991901949205296455720716424809607067550345219079965830673569120138196435953419635114156702250140896406020655179325798222880564439833736033955417233857243733089599686987126083342102902512533945804036256012281066869339163955787079372238677874572988410396477338562794088183367217364711411659868267969309335282790707700498717910203144824748450719854812023773295866869449855982175744166039369110678120677725139663630053018180001970904081502928939240458134871533383553531491525612544290233209833897633262182496235357773225521746059951602224362334939057251935514807442964942339591049096020322371560283407950136555364199487294239907428833083775921815784557726143403345353374904576224809774516839483608441182693272111544795877928999637610023424703736462810623858648435794294927680685250175179984165403279603092119148698772456818940507207343251922411278363281109994555407966957964556213219559315917492292204834557196669626552799778248513712425104495043696336569158589626099954997769281186131831384813855565018400026168248508806081226894428439485649925249215684112894481023354803794075902026384019081148628941593400843157395922027731171490403722728907334257110911856140144806910656896995753804876565005370341733143915081124269074765879608429106586897906802462503725098764935816862852455606843186708870047129445668588059779695136771894185812249446344806701232777814112519251508087929793413756437180050664448343852256793566710035023983887003661566486991734353733211861968336364256175857197297632437800134005666019462087033427098487872528301506292103198760355959970400984856505014287361905007880942124687028394693212644264846641985759902175830397120385694062673746425136792365842578795391696284762152420988812314704502128091068588578869157870739297511944909360018231217822223686677350970682533228940465053069439390824330126272490489517206656502889083059393303603656382301195489030429372356838207040743942703636912453390511469065622157060752618274218701047456643851720542591315827504107825407306049171571045212063180110081677078524811244783120587221299319100088071713668195265394221170291903218009750626420260844897432695778097074241582418579774696093934222812169617553031244634756396244953863250814213133858900386715732276651834438043298819796968272425499938971443246868037399373381065915028461364852819222652071602898499876640011107861300075891161660153493712947548964101811568495187849291250085879997447456037090171848509036005948478419404300033535561201170143483027576202898503429766782990213045656822815433401980037863698249894866901899291938556088315588631436707100672403916670726338157311484811874736834641101352184436564891287272718303367844441863161071317847577503551168689836884978626624242525572820413189837033886742838797746587118729801244164)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2773090875319465704250602136577,59180397855087305597954,40891804032531132069039587005342723,22717170368646996357193668638188549,146526958501593194964823873141110372099420498437136,1484770216318142044903510951230084994109347639131120668,199441857395630394811349505982417752652460533650407432450740165140441384426817489614251204,157523659903766056666136142881540056327,1633829685685137642732350105802074267073257482703886007165485612481719380570946140397537174792,59180632174237241255177,493813060389890547505770601481871279633421888073510333744365368308859518147392971728408421909514091243279554669815060,266530984253918916137299478200671806778,13384332785132951215058293886493309910068136516947732676031496024073098619500057216434914960975262,13384332785133133377333076235421702868913605073969124861883091879392333329112519742104797033113040,146526913889208443221616025464120434597778743109114,684670135356854753059433345423251386964261353455255941535843774675453008554358771761201143513580702834957053226755583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 497665258911482971767849379284364126231819365217861262212101166126334080452133442051321820659733447463808635143965517279229504955477955018220534914580070354080495473317792375536991003285218045967248774351733077075550370134771839064894164814411287273257340987784035588456803543943550580132900900655327163376969171501776280530015200390584007289767294147488994384599231110090986894879537165899356204222187113448477497809470854517035928570084905508437056719914926775318076836532629241810938007630538885701619000224624441099202288226474379917153403328308108240553373871461500273167249532053343283963550406168449845903496429606465440130190691948595638318813711755323112696622939077807098175842095552675497066014447364493575303000561907565727514667067426976586595627825306115682673690434994810940944849041657001343954913783671005540731638384546637320237590876223000846212214986365817587196391796362144412773894029319244224711007875517789710517786850941962776420966242146250515145205750324254287435983925658687894341346588024782749467239577412145829247151870641967299632520608676341236989057781620460766021777140600774177358212956670637660716603642169398344034852867247356698566399079486789075595637790150043761361418222829639130709960370128501088224046782320545220829513809554256256790452748562728888548531575505256132076038767458794877825030791507279332153695851477534043504462359031692861856156558963140577082451370127520389007623250766179505937487411863220051005234299118563761962356886033051371247034824638321146583262599928462059416206816551437565803833403079810983077367714365165267183301267016565421977808809188348240172045704375785292063100833214383724368744736985916300019244564704119960519526323295986133102492325714299767867044824398554583877658697070718603383984336249338170215379293454606931606937730988591686447605781493060608728001148533900459166346841588177068200146854109884212173569721912116730746919737382364192494979989241702320124067054266767937010414502939781294254206839354921103150170639095032445046827190244925260266285377841516744203869831758799924432453344609228030816815105160901774574968111043210250031391970556330463810333996938605791535253642373286283405956270338530639881609491510190765604595364416012666115425315397797870348849860335536806327992325188751268354265624195066085232809838814298039788959093064768407183217437814041643908978464719961351073460390291275684605535215822439676021165707600893199424113315724393080070153040817877527893480036183827186867106371447183837679271530496057917489730793008654291867553018196396285832113175331316125899107919010914319449849334476204612025998343724393197558665711352044779879607061210662434228734666082073356618822631579357691405812710200423840495540684961732054645681499943944121900928100909234946508785987491445735559925418889379518163182410278256009090)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2613538739826831527035297970810331717445232,199442100303361528653851331274667268929841001306626709858986878866732491973112705465820926,898240724181761008617475581221145793459301384765206124106275703751680134256476846401349236003705467283213,4991675296939835424658936866574,1023761444536105019795484573144135226088179124683417359,145738963855152040215677622041364964726007647693905339642380792621468505252664110206795970468133316503,1633827695785004201533016387969800931622202998486381755901119479159357913576653998449890535398,13384316483870754411547776539060349682855731127967310705257001453360138049244538348608812293924861,38944692687609505233989608139663358,2700747394869296984714399835078084209813503]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8709443265630997289715442503165608931342271169885269138456470213940735977591195692850560108639020571352951073191984224292632218969628914022483170771776289809864170779509543256823970625238504526462115922741617339457682865074296622520536192946920713908535831265150503976143992041765408811608285029775962444403887177732928751295700869296818973766206693677422080820268000031252498904016979735846131821877230200595836948686626613018729355811829034824508901430710777597578228210719182386376998236124433199794023377742329157781303211415708703197725523582985284581621343405440409840254177295611534829750786797343992394192641809349052394832124522896031183189234709125128958821314993488146398990179589991810223405341078624433183000947388171671245555846376489796468200968621552791437272355453256775596659763321699884583770485909743716967480157878558406377884127292209380838118536262457387337279599825896596807284097346271625564058726961306302095020026633536308108618132950300410559253932830374178287116946052527033297244615261950241628923294500964977233254343608520833392119405975660911569133777912463591198542572871664649759242702517909204878623416617039176954845171428145150119312219195526129694667202611044226508775926899190099588685218644065293139699870734410188313923712653921136901371215722790051065143716638487461242854317619019403900523861272969680035509333453617412539535465100937809909742983769814573308770720113817175586894985482835323059549803596231735287540804246076132347509082554355985299705288733741112227035692803982385475696752308650496131650953387399370440124120679561649126856264919429119400591825225439131324839853437614718101279668378856164319702245805419443927615028499963581483506800766751256645804033740779431212875823425977672158353842876686511316219493916873242209971817724554194356828580581023491608824560528388625979817363478011675467190197551581640005291783893321705243724364669670318111111207179953417844090611358057356030461783132103432028066412818578721926922305112699246744935791731124833581805099907060238919999447274075554506408260810697226681821677606292729362755021333638164514260585729090584063662382344926512318227341896364550787122671267609642279672128766442130169797538774722870549895018263503831337860425927681292937552508563204878619635899224616992979400076233578297622805800369528469266257759799391072112941448207187347102481136632898251315836077857500614931135610132279140184266195738923762444230402065623047835880224107080869902553133698660364318312114990424236881387757240135408812988287087014443007059377818684963904382038151728070409356133268350502608607611830582202753048937552014322421667383602474559015572936320477044420670520940829497843871950143915429414686081911617020071691893270639867136553019219165005528068358509029162655190982086396)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9318662443786816852320317512389188466986998636867277432980,24345929857865038429119812741994354569640818093450551926535526694967421888070640838928,284473939554712459540521088403316812050,11280520173231379643402818738217885603405115349482460293395,291384330431837043423717659,396605370231454036443801253217691733767455415258477836296218224935,2773090877090515311094404000041,41216391921714895220887386479569194,281815159094116242346535352482077518125,1393965406418169356781791747295670395480366,184171330020559239807726231673891012181185145612593,30921036974397719368673511164451676255514367273271839813983961349976336771,329669314529127007691835871762069334405,249915472591946875247150124504850409862,51026364568961755841042655510534944807723437102815703785286032,51026192809723271290735244290840707952954280294859932688722329,265863855356081473728690806699112016282,22717497184814858886349021979617691,20608958621997099806598940055841181,319034922496905530538388071350059149727,168826560047588797230282430897650968994,40242766921588386438197733840398758,38944613459447138291297458869676455,265862476033365629314187964871353051560,2700651025433954389870162534752951322814890,265862475865004573717499145939866626475,186107578707762758084808371896670890413,168832483650199466550328321366277237167,265862475864992484459050771678291831216,265862475865002155865751830288581274033,502413310414439663093255563673097127604599306467655423738672944089227260564090800920141711862855265643515487554382258,69453588567981377546935186752753365699494968563870672982151854023626618941148529156973652740607060468,249905248999747462533502454780260035061,776729177420130318417587986293675895772375071962856989751007816189,72154531215848756181765754935956912219298039771702872618927079459148701794888922349708240489410263182657481878015]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 35424457777294013399250061565373573077926912844975585542502036048720910796691594100511311343546379962618280076798801286747145578782175199616506548218122107993058122101104364721802229028396320977878272717180329856196240985526111362330755803238051063952735190513359822406472833617719676095727739087068189138870610006113817207586136053598683995254364770716506001269409174211921921387753847869108636789083063190009632215325076140460583328139239231817516857925786766453664753202793505409647797793141637466719492935548758424093942237221925399484616726033808127418073959544080821440380585036573401385109700119045942780631936740767888689898140973172777260171283878535473095268683598674823061633350111063586239008407047641924758862543374330127961409576995219837030053415924486948495092347155690288993508662065153427769575305756891529676579183454955782232474653509151465438611553778642363754565484330141413396491197886514427405646100012407767011457716406138938483225653744425984279822323588462239682310828517566713964160537492935759513577893435052991746626994157485335023444842500234185950173079440368693393986935028098854940121345497406287068334922736537587622348155664369121333165583974800455396137749803502083511801710947319127689534655800237040831008112785854160873941148834643615668545805702455776569416956692259941211142016039967153388302289712057928377199457371729956975951766821052050458130071467732680865849328981457959281994459602383731631880302245874239159951099017739994686611588646633938271416250935293843355373456486131586945797218120994272705668600509941875324549518168929400657045457662031130536642500804771615579693937709016443787886246977523524438257101458995478572633907810771684781067152755952716315928667275944177422817797467425780348529891508007405118906164575842644154795994635985937614653428427305749266970451942764303341307283961565269663407045387293795185524824199713690089250384124889530576418566566180707924837868323698798817646888464682964438316238703069132006775871077047046475131260500018104263473928375738034985261237267433424326862438569264489334238583050431202559545997206833396350584244989037850943484162250105592353656500837027925145798777225225192625701969011264280752309715740663967699963647437281061365451998712618775558545123028493734821376663839498824695116856726962705043334258049006847651477585718396071998217719425441887764959894498051024170885122107130159610734214654050794837508039877809530570240625432354207561012132353876620567654384105106448682330010478048831349437845109810768704373595380238089697984592120873975660991451159315254286305465215786088806913135344266072560466243652903391076645203392027314314552155602639543045391535774318878815654201073151337888456136488460373490937951799638061413103952740319108049476525038551832695070930810410540978827862038607669162152922550801468151271303232676303354611070416397070296980323495339997776051898946485885078820)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4317508110640904677938312711475561566489409500204304137736958583867514016766007148384291984072313962204982225462373132827,265862475865004575045682733644121647668,85978444024080735532254387387434959757260232686097420763015736,2773073947848801544459461995134,1436839539058758855902695488711045253046835878170405507,2773090872810276149267370617477,2330412510568539635707036219505654172625542,22717497184816187051922329067334293,303082807343626236128838351819945290473,2047324826974994350135816183635351877987051,1882543290307995057322208814394996898602158031216560447107188873101862695606954732,303082807343626236719224161600209693422,16821920623785405121493866498541329510943598643074582683427029482363769381721314794208533716413169,124843250561833465161590255563022625525652643263217832263002379065234173017299304611064562,1904775371441559766843534443516664976909985868272363435402764729231382016497822451,2020864531288623277689236055658852712660059856945108462171414303876154898568094690855724002036,2330412510568420792254043693303688450157306,36997581385003233618575237218315044,38620203839676760889828486517533489,16020925481335627979791378321913380107472528247795312614678852577725330799541684858453019870112562,15603919842849258041362773801456151164008216314573959013462350374020994746781092293427,16020925481335627979791378763625146302068610667564930626437994946445477317670005382897368977386292,204715715923834481203254888886467472181,22717140643577763027027608023083832,1655305898862643779016312449829838001588293648456887100,2330412510568539635707036219505654175771458,36835223056044292600528628558703427,15239595316810570132486698817011349112901812173840509284880303577945393028651685522244,6863499027326020422,8378056120747733829022994578588321634104150574305537086206978257308933950958270091832599966231367,3723877189607530601369071561544,38944692687610538269672136531520329,4040937342193294276938134891339,4040897444689587798396746574668,4040908328268771496990140410701,4991675296940123655035088055118,4605885061461110506099394746820230469832037303886883024753902608040412193212057203907978631731314377705499472,17363525457497287766202949944224593,45516262685145087719932526758734674,40242687687380357523985071749999443,45110614493072054311453581733014358,32454083900935960995010528359754583,34401264537854363229024622731242328,34401264537853772879142479044291417,329668746621649643997866837304199883611,196739374175572056661589379931584080732,196739374155765016032969254536692902749,40242836246230291235576752327109470,265862476112614344452955567487149681504,4605887305034409339623112670060140007970605040524508915060228717559538118844336469679024166043541000688249698,8378056126716948198928983715821782724694627572430350757029747554649563227765116063489062737554280,319034273459794587054833357395172797289,32453915531416259787036344963312490,9633825326886135836247396063248308472184342031109780794447926435326947002442705268313555927439996174960012139,1377623212580365090714911987655045826489196,914763418078921338221992896317231580031853,175401249760803626916392456764426500500119993985902,2020864531288593634914391302712824278487897632840698025055339899891760797426588665094536178543,2177967336576467142736480053501428396206966,131243421543101464410450977546377888789709065156146550074545725201940498115998547791034758751234567035,2461082268451173156166891621352388945881980,319035490404372015081148708402098088829,18290411707001230640024037712448197339456185645559373177136881914997705326563604026839718653602733,218672123527619953333398081840361876402,1768272070466017667987174847206868268650109689165762390756616007260785982960777494410056706996,15603934673284483407642743539447740659844329474889693489504627079303300396809640750005,370019630803487758291507932822409783248624500436674385575340124450153722031049,265862476033365626952860601650042645450,2319520151027061961748890669066184359783371,201928473577675710182080654851839200206082647710654150266244716750931464549161227690453966,24528055066510538015810506701694140286072763294192508639979510462987776041233246858192,119760355258367974217403687519142324390647145111659632086444146139733471233595178100521272095015447505,45515688268874944163629940619848658,1875132596596806820815100271354440872499548752197959451008663587725356255309999059,2020864531288593634914501730654373329684396301004971871052070958210629228520659131867683367892,16554922240316159057219599723687055879323171845064035308942825400086353272757823473832331705854933,218009618266481634457465496962221714390,32454083905771664201411451020651480,329669314529093158359488726065778830300,37731410423494065974837108102558060082457675207055336952591162612198132934237937709612685250085577762021472054238,11770703290276166927514537257706551444929218107587197316065,119644150667692978085546822934545574883,35569520192866844158950,291385508555258670204365800,4842033775193935180450388706375881591341327935403723341643275554734001931782938947727328706290969977258315119562819382253,8378056120748401562161005852176067575200274332996954841368426809325601086325698970166770662910958,8378056120748401562161005852176067575200274333001339346280419518080212140823847819225738460539887,8378056120748401562161005852176067575200274327010644134861048456363308011519803721656070966881264,1022711928802287709112770440710595464442881403103431935066418734899885815300082852126660242417,8378056120748401562160101226478901042423527642772034146127341941104798324569694897461896986242034,8378056120748401562161005852176067575200274332995858715140428632136948322701161757902028713503731,8367245195148290583564108389901675524342719954797963034032888212307612577370933896977192881678503166461094900,8378056120748401725204409571397916926069295855931068078749290565994303497767969193275986855603189,8378088720287216186561198720454500622824023270193821663396579678319429861687163911101259367066614,4605885061461377565596429838407556573705618650819880659531996650531701749738660389850928795487904106065013751,8378056120748340853758123798142601342015686092044811559647328077003268892381999380897158304115704,8378056120748341001980139984560036132830791582156526772649346708061113502466511957267541970660345,1022715908238185556079198370682488377474515860613720521146287768904602824820396933812656286714,309095714189243229395920662768814026883411434616506296090431572211999319299344988764061784525035591131931439117380603,1022711928802124654851775911418509482949161350420679929884988800012171288240686098575260134396,1022711928802361816049882282624227213777056701400589888731839758043580063077411019004272192509,8378056120748401725204409460969975380232465898234411553081625124623144818654887051039335227337726,37731410423494066108393344305368829736218053718983120803020514883254519042321741439784495963115684704659058469887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2440598172042366718173340159234865306978836307921812191673113236977207763657373453929913699688918565762010507369476920042836405719671647787368576902688759082167749281102060409335780086296534830698829079820718193111075481507373133515483336998964173620839190931021756579656096210072197085824002436073764628145641414684195128878156570006830424669628537973613350583271485026363982733797136176516209687873590101470399129060546421567307975540068387361139781070671108062443830356496566746097396395468195653050579810110809422396077530097377428775235888787877334430894859817101355131884454791769673436290888242737198645628180065461667224778560077693906953207502230457006042926498752743957699208625925310191821068541157472612594550031715232282061729090014128274218705703929473111009777239596520215562700092868597675584587008702503584284692421585639185006475964818092304195999677295444433565549433762899361415966137466104160261060345305532786902700157936077146314826745582712780522199781612172289137202920694723857872521581758574755840369754017917510088326659260159746360370660513190508561570540354815566255199682581135281742510586212991325684750828882367830986986340793701477542402698003517868936918396492276832955954029250215315505624089567867434952041799348829616075225495922074392647245174164449216030273811557785536065939651399652367271920651154374157324008202329318211428393138572782283501701003379875474068674110341808963000456940825433595446288911203990986052547446166553298787225081556068409723618264201831919941251006674018658396009455138513693522112472101001859089283295744759894637816007464147285464026345946584110249216442597368157599230253669177654505814147018993320548819792316130711378066909724103218492486644963851039578508056068513378976764353574432985695303841154562807337202500974870441641374321798849869890265189058168128322015419912093737897591074088357526406993817221639463517832205869206523865178632839211406484984688359399774862206766581247907191615724623712419668153981476986396066260718800847627722220577850514627035365938153067504619357208843042653490070478188003665985848644926633712213567708978555628371708131952484014037981273466712651254040557496173219423214030659180650708833645787305126316859890651156496497028574348867607734604659157082906201616958131900504156274579822820579206306547594294480122597324538145933199003530163607534726347621231187293093820193103524614958595819588585245078417904243549545621122210999609827777957276350903008781230936877620182962576752485819572277092801402463516326735223793871918978154793165451009952005192756471178153626841506134631215147296434443350856605477504240132649351941093000032012248474421314805936776644880620952598828775818839830680609870937227809795640558622115262883548889172381030322317165093561528647704303789481124083638814399882689069432461492659929548346849942477427812270382789763296522232453358089727713739923852212410347325718949049498596194046170841725453074991623515960032234529639162846951179897646560497688768862231470024100835825321272679588093743075184605858193004208957755161094305912681311637480386305047414433789179159289039654119678067531302509954833081880191517240083304094165250388986980246921417611431389094966102954495178228710960220968911357036974306973895066635171414286254736497241764316290535555471373983622519343388849666004138259530783961813555350547176792715469857919499185130267771967686439370183862540871669)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1022711928802361828714642083407125424326363445401319265313477751707016886357884373169280134144,8378056120748948108241041768887349531839133020159418793452453254008642201950515580133604644629505,8378088720287216179150505340644469967561199767964602207906725634547494257064673966150272921644034,8378056120748340853758123798142593114091042366327117885046188569959841691128588092656319120026627,1022715908238185566934706736680881698434286721327647209330110633257738996527823609537170516996,1022711928802295112568371731747911720519874311920560028913479635701129167196003318365352897541,1022711928802361828714642083407125424326363449785824177306186506318071384506733432137077763078,309095714189254429213857664613773636923895577865887745912486891049814957497571175886576352778625104080503951644437511,265862476172035466486101672482417683468,40242836246227191659959081292311566,22718210291474798481321865488083985,9809162818129527356008302993248417612087987719813101792274,562241828791582429069248884952756713385882791928522396122032975201868983514191445778072674742968173210646,15239595305951307189520642280208806246476614145004663910300070370393435487464040442904,674819483409259527555644331554276082860524134071559120753842358893321749534331812737788449721963838959853219651005468,319034273459798213832436400037683014741,265862476112593792418874213611289979990,8378056120748401621454697504334664278905058030655028302473684253029882299381622704394389298883671,316376709854632025208916515198828194907,18172360150733416807313635086747579145497076431612923976930777202738308962282114231383894592607154286627333588017046021182690413005352062,32291636445128713828308099138694320,30506011840787271275027462660730033,562241828891845356734272393922143342734651828610478407669729961590207307655461936819194264429297008127154,265862476152228425857535588083494825140,41649108592760665560881763477207322002485887895057880701369247531014061429275664612396251070261855559479915954258557660572856,139445778675772623289245685205041297942898605537592196102229859138317953812100092346086449687684459705,265862476152228425857535588085914578106,15603919850087809636836663768868362907031375696124312777111796215616022633805404187836,184170616396712887233433888560343615518517481221312,17022169408402990404663121865731262934424364852388538435449280977599236225063547784036638135954625,1376997623187579777367508482604147636084280316687559924,124842764746353107281710925041324674027352770606482353268477369675045552544586446066003203,3723874771756197647671709314309,15239595305951307189515704762200564966481227023730684145558495586419663633628472552711,949720403719150532012271665640368929883253698066682475057506779811199287438851153802396382970666079595785,24016086405475827249955857102023946,3990555941325711522375548962006304073834647110614004200174432272100624,34725515690420118009519416777518354,8378056120748948100830348057699113024730589970623561255672773980234655570008208260106200820493587,2177945404639055260999187096408658641693973,124842764746382060053041860598069561595246092180934281923410297557068042810749638324792598,124842764746382060052691359898430944034509102520000164378563850957544703914833755001859351,124842764746382060052987940704735260315656758150760242662063023268222961665787431104294168,15239595316810570536907291387852399373323975292234522659228872058684087897674893241625,4892628003063159413461057776922,1860303972168853015538669212086765777300089364786715856276360550873342880145485083,15239595316811454014359573914318470611408376925531697748451598713244293662982760049948,15239595316811012302593379318236074787033191195902740877477379808504763261432436895005,15239610140007243903304298123828252969878772950610099164034640169068976964944884411678,131243421543101464410458394573241952782786154069918041419843322057335909719198502278426093337346321695,14619183992991966561939770890111807026195143271309589721364244076599498919517874683710627956403488,117573104513213110559977091450137928337618239339102283963597234667369216342352235979030702186627083553,13284192091562690452358824747067637358964426801970675585111562284901630090510212624696811746503970,18056788124947745350179374537496248534081673687054935878130921126756896156715341761131237035486499,150928678066148571729862769569083935097547788623399078203343049268499290109497800182254351751999663396,15361086231321925357990176922418642744095302005969985988891456054823264995334697790757,131243421575701002678603410974036020209840606202337878004683375887484452447670110484667731891536276774,4842030081255854299828490808568900622962919350803737850328780073377647965597881565412321155423832587004422587330912070951,16020925481335627979791379094908970948015672464433212015735216664098707981848560030698531719753000,119760355258367974217403687519142324398876073969054388913710091269351022275786064356308731355489381673,15239595316810570536907291387852399373323975292234522659228872058684087897674893241642,4605885061461677999893885194334355627143604423619696863859944656459410203174864622643755193605335120991497515,18056796278065733036558176975193738950581035302569964388226210625162362049324054727800059222043948,17022169408402990404663120982307735482750208302019783451111297043622029362038042495087373057535277,16020925481335627979792283610178195932143398489852255767553399684786992444805352416430407176170798,135625565870181192926709442453987303039924122966483506394370916238736443235600255872417531980197408047,15239595316810570536907291387852399373323975292234522659228872058684087897674893241648,562241829192214443176970099015577648023765664493210514331444908311662334143501724765138580640941228961073,299843710674893033395236146,14619183990008027143481051147647906525902206560704827874234106140919477627307955516938711424576819,16020925481335627979791377438314596542796323409598895731956806988278721378265800105800508562222388,40729534855809119949399612855397685,199441857395630394811349505982417752643481067590646364921296725528232541554051440070208822,1075147476713385540752802246044276001009588062735611790585698286542229953188352994185366984485322722127159,137805340632189343296211762879703268049279085876791346714304712117374751880435666302175513981238127928,562242922884326444974302402484877407560879586968633008848824813366041524560211548195008741396670604389689,16554922240316341182425530462529527063502656620881130281891281591688577904574812535042596567264570,135617922992667488259092218716951782321231766167660742584726713029587588027103955447173230091336953187,16588297037752665858886868477852855283681462692797545340839720025186788219589594838942175552089446,30659603757594903184344237200621039181204789838940563692101332698605537262916961054058,30659603757594903184344234388430421870664099197039434990197968390874498491119624007023,30659603757595786783127799064635260067080981919085024436807389666759251143630931897713,40972854390794690867549784100056436,1211770538553884348515124906450374656768433603216014262727792024236747258933347928801996179889411718655352,7780109547267281158244529727811399515294283072286024770547711334242965915699660952863804473094672512586984825,329669314529122173021881334935001214330,1365044001340517159638940237045504754370606542339976572,95279608934313839150951886531711517844907028712702697574422353871756522251390201162720075134498529122870334648127928937570487435244572093822,562241828491290733582288586361506708970610713163061390813114576231999852076759704479330417530052054363520,319035490404367177754430670610466090369,34014232594604305481880602374620813691574289084209646093887524557444722053,949720403719150532012271687878783658278128794982235124049366914077783467687165034986790477209342297877894,7780109547267281158248508860100539446775157904881401271474936629651957542766599468501583358025993945079721351,96427464940358704184798752240799692157618844577001920717663627,21156323113378593612148565308689882841086311634698571884874712716393386489256265650488126329441763359673893050701908651027855,8411471665867689368103956559601039937056456527794457289658622308033450502192971845781774888611217,895966530173918277097491613641549839030387524146023305182145173664735411525664707286657497087290265578900,663033076720371205791376409817152741130210630798757729426641323196302035844046291594683058123455630257557,45515856646856240647176591671274902,9913337550499275475779201368201052964498172814655693451857744446967654911414089612452240694914459,38483127561230405373312734360029869782903275857153008829495433298333056413691751061138812101062987364771763334567,309096916899953294607425956636383521873353173745207149453430975628148843006761410886347411130252623521267813426769326,43833805884011015843251,75909593922657666550426515770662154909313261196379718815156330784512879947666125782443689425427829189365188799938,32454242362096692441856261956840910,573443287033259044829716525860776276692630817090489172502448636934792922335028666415506145208344309247439,147720240809012584027189752175148507887642673945099316857656376643093381485154492943019472,30174277435500743263604534309199711310419526362996543313232626064010766177503518666202,186107578291811276926653926958338158044,43832580728972258979314,9913337554478711573747465627631272657943238735760648285262662674024718433670531012519134484344314,44645795060774586171888233979761231276626939032664298273412689134895400185546357481791399806632300408835349687807]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 201282833516242963737264183283885608988844075161800671526296815516133928699977034024215557569789288324059660458529116606643808637542632802412086003439948407491910892253039867689768164335065378843963941119781511246326203442468888848091490520393647511479535726641574792331040030021859715299505793861866807694616909620016466541078957698939655282622837895899926339811405530089795918081012223929285423970761167129586794028150088845649670851142532814729663951821856321983312743698470048787328339145101033832739196154634438786225107485048581776955888414402452945383192534049977007954151860125254480693204775409888080444177195703418023949706905145082165328241778542540325741732436675495256421124097658583243116547003358907197904736809228828744565951752568462649746765436296370724166621871829611991931596215086940773444417396752877135251743717196741096999533953276657503831541771826355456470988705297942580556082475353888641553534603511014223922621480238561448767435006290709735136266846788091712245243431053475220692799654075181561345162215969274867857303364991806959335887997459873643169237822479760461254828026334890316898747753455409321451907529975036157720491862472828319600368816900056127980805676964624570285468926968335819518348882810720640844953825296314186378921666409163184826763945722992549543139951521067739828453117160721581530242697831250054823262836433732808154842520284193440235994739298989705233057523785070208335388077927786125936481179130227882038048171942462864200407423950357048103833619687920540236167499673086249526867711104961467129636896647710163303970829559585243572193972096995494773334575659879974717749399560770509182295544585504222163931235966911730146566663220736498844150044180849274366607507033865201426744238996540532489241157948059867068091674121147804198006449554392902148897034903913299497771733587441490832205418060209728241344024743911163540373625414775700431583800813756313639057224983007164608094913857173403317216325917828178974373284975750193480818618633373291632691798266355055817602322435132892665337704670598161187727067702669379050408407974897142599662769513481848112968180983775360181286058286752631346194277242672366567007450384959191454795219544333512558735315585508887242440685015412747543469879739933323836295829542253971165840910830825290843442418209751823993029620075268621395924154864903695151621129078405211271212708984025172892809076762295429545998261490079859366672391211244013087694047311415104556596310541932923905607967393056524737824024549641030007683452750247169403703001201934286719644319887174214686627330564567669057050349033084594279173645956068078675384832145158591485895598881632685645965128915290415473414772597740548082774470949849440408945536263145812979230019043509047686724617639030026161904149575006504512736976667799974382458194019130832867013143140574654172180313241026307343895710472243652772564641086506292276802674515875191890118495193195970243131965993733193782853878395248702611558309647725187333560319087287163438297124600285704471722718073293767872212101383456515414452685993444735461955826296436912057378883286106114087728704161632171975937095708200028892902185710627706502444585538454565702936941930218713326421598408253781448000823966922329775254849888370474599715768598041798577932804947276669090656657283769034164945365920622)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2700651025433954389870162534790335255031467,4605902983247370948438867662312391334317214240861323463097302383965158889872014613527370079218999760154373869,147720240868310802231181239520442462538418179117629107690536476596242116167760703165411063,265869696888132241756820192842828230394,12383761323326509145981638241215522433653920435412744548098,4277343923390307717301105814665388194222408481078905951644613826707964159217989314192925567493177751252730201216720678662,270789267878738493141764550036616695043786159039659244174790398492613352019345124554365013774883366707176962815675178924646706955,204715715923834481203254888887809650444,69180182227383499842109405927173364000926480121224939432548813565435694332945428901854666747675783138,147720240809012586677635600518209459147923707092509351744978267824086168656454439483322342,206935529756204518401571839653874055136418312563467012954654717477829131370385231281280892938299993949597258833292781295155904471101577113578,365737601420709751794215830464748182026961503590127263695738050292253557104696639504615549298873189354216464993857535]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2846009791118382491269828285555535810340657999927167130590527060955225548468541380861373656604563922101085707215910790298987903387161174887903250588491319991399093076116193570322415752121216540827770576698339396079339330929409035502210416727909409481659973323825456374116497732469865347919300895236705184735429334097584427717008153845483675518721380963834849717730558189504579963323823644437111308062610994494720057987336198259442345757960824946269982212071410135730137520124570197885897818400799921241541016504919755408909265118015046094782549675551766729931000531507382143266281557902617570342276838732176508578401236582277682052038870669133799681255566480215963061111215023096752648275253253448699966498933979141755486097509771104785897827587834257196701820402963129814789527953776025257394263191605651681579997581468036148418710919432075758384604314216605608010421032217549314142805944975976742407541849305359516096387815901799760103656240472060508136087171055709386749455568664717467049941565623818577058123851149285984959839197461305404464084815201969195519566045111266110133462130595493758596248830829093408176158654182460946528029348044172924777706939740261477156621425152625000665877086186306168186958629698310079860644873722150687746446046973746626838742468857672514297743820447785578398431163528735170100912263970654015722972465613767207441763400617089879820472587786258472753011282860897931241560351723434965912244482984416392641743451343718848971745646652918407079877139141542831703126368529185272579904525864490754789721907530787408274304713835846544741883124635662483365696650879227665653183994286794005900639722213740644730073661796454177962622761366168283758097648733236772321084402382965893780275940255426762328498612063183399526297279897880355310439500096663499119802575829970707383040446102206916364860032607391687563366095070077769358495675846692009217098734740408307431873170539476882301106826727599455537203185788374329000825010594257165275605853598954420711528447315838277537633708225428892646141672581306152139469188848500878820326046144096428886760563149434536964896580420031610896588493972558662135623965842351530289087016786163427929816980893880971723300952129427858155698294979081220072417553587355528258128265409539787736356718247980219476131134384658305619433339109963123660677915428614906075756292128350045992035038782216412501454032751641020953739448006699481483591154526115594317105166259189939324256983697670031723346202508724961973026493616088453917963501909170912542968940639042706455034699260562513234894272900952474068783233439449453791840837408483067255876748151818767383363027320847557651572014369963076718672212098713936747613240150516339608280689081298525100486891175836600238732224051996411994044963804876111673627245501618994959490939642761452269)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [29202602088426489979938202634517620887099176789795919795868530359455072929727025524826,9101619420994588242730067582576721873857843865129032667598854327922057823117113650226383990388605766936834142,16588297037752423195733057741043713885038410573017619696198081589490027776872476749921678646587594,186107578707802654407743112123831824656,18032255958131418948631561544817918123052995866531098482467136363315982961153713221906,2177945404152109065830500916058021631111443,8378056120748948108248279768316155734706482229608007917407287500872183835559263631645101817082134,1252389994361004062564640208081472282800408,1312283015550848863656210346978654516031771,45286368942820320804452383155081914166030405212732939241497626993358650871015550123294896810066409440900802213719534345924896,1164651960042062072858273636433766913198849294003527794085856203235383455991437175875545992880743932053376039601029183848175842944408703681540391,309095714281007810134028705221983476177207089801580470375368535132562216628468676296792053423418872168096852063924520,135622261757085864217114952024085435949317125875741414793199266661642737143452867919887955239790293313,9119803908556596870161720779931408426004888473192784312902764441235947806357979506325029956935655794940162380,75911887421273656621901455964972526850923444980832721653306809640069534226875913688232396054042088874753097478487,68633035765620807868807651521424134851142865125362747746986701486178785727570458484837488277344858459,460608559431332672772878684,56230216117080035275101,367550364733101961322962358148443418974,265865153628366511802365025487315022270,57271559985766713605001705338940704113278292092039632516935845126851791809311093082666246748062574053857802957265,1959753451998507157567048110308418327290992019137146071164613308748261393611210032784440046036,57271559985766713605001705338940704113278292280775717044901305561865163058848197928273247266158967886284574536181,6991146023366529545738313758027534375080349680137854483604606496050248449348601742140063997558594304984855033,70000401249177129495903945683349325357661906594677015698344555820051910809396709427591786688235549178,4098606685368318380837212905489200863552219118482659683161953955595280602460598783]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 576331764442904915828839698757070199240171426291031756628409747696958793672195635216966300442774781328345358024156023983421903881095371421099596889377773740466934844779396246677340481895139275796191758724090816257039581486008156783286916769704679733086199169312604839232965146325982499072535196513668430950646382404159805988520944698100274032185036597360015264794546169905040275076612715766224886692454788334110338704058587636725725522403862837601057658119829552272151226234745672737998505024283520192303806202072037177559704430439156689780750933073435894197413727611942393104849875348986852313071625898207929500174504001590001104478801329306017826701774804961604896745587311378813182530007697842037423319734175062122466445278847605993227776486492833992895235322108143352047519613318832295590567905033172443269321651595920228375716786503295398183678891911487085061821181798963595252192687335508425163849566921846390243810777807232165625658551197073205651689400360463893727775241093210904088082023812681458662891830645980424817483491665071009365157280993713510151269290299719752264793794373940803847972812764058535482884199697239915629477589927054491551604100044568296168209374131793729287835836181079939290017534114422424067485129471066097051322951346090121895151234809152843450107186610043426552880157630584981439229496967554419720509491868940254438028663737655276543070062285596897062862478394459706760353879163740776857156793473204965835120384246641261635235728041623615975640317657294828226369903039354031090191746766792270115411451320623547770697995181172906555544186730941719094578268615208328497525490818355985162371725139270310236590856977447851770291382553473191977773206589385846227609706987134575482989332941922060925782588850861356584684488615547064001643564728386010504814282894614413470999076337835849631840007419907454853444945026548152482942772665955312247793541937079072210825309555879777138337980162519431773583285895480799083929109034288741829250351781302203261565294886889497806818606588648453079617409530787544380167797402679209537693746047840235540437443566152980975250945493003199146845212541291390149374014106208375493195365773607147119916757584522814546130126452178124288140543086369027095844037705183987715958360297743298597129875738734101475856366811207220310774103566037975151155713227153204486960033765357164855650505990388010253480634224834127265585731046961913220516726287844784889795698672893157735670335224775022579695997313707172289842706128080577624596324322653440752703613338969926872265319126090287109335161102652705269754106957693338755270552621901600347611992847114790631385783045164447144625007694485681174186223791096073118229433914424431805117525747970476639168535680858222786405764124691194778132532695245908548304008288610662988965062433957506045654224424903053098181209436371217984866836980812735180048351797378764541319416597870415042359316)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [80356244832620440941677802792918658559217121908442191798317687,12716840910479801608490669848298282073651166546930876892990409281038080787536207949908315794944706,104176193856511230114367701453948901087110194799103685692767167095285228913371266939479024943686070981,16994218752869318212232950791518834143896122222,104176193856511230418050519044731644911913992788128769539611699931223826918642150907739620582575158176,853411380072552226276740721318724227487389259260385099759105269560055754268096813832951696099627585614845,334996367796306335515159634444335920127]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 495538340070807380382085247036514763381868504788675632175811640339664371879455519253797977547355392311020848153644949514704263416007717578778177725476429356854526747222622287885968598080976475514843210591345816661906269196097998693642839264533427277018768363472291684956505392539810113205282126947813254864126476816482736457723431605037734807379438827618474389004093665017152478728075018131117105691158083251505482700440754498867923192447566866545162611206512909237261881319757566065743492880606577963643178107257594936386990184376838415225809019909487125338885540404281714123911402426854205839930353524997287056216638656842862652966505265546875496446590677571350760885153205330958030187354196510354809010395204809277026670817181781318223699472685074428081505967874742692274756880137540923424475478172125356062740166452831534267217941448220404312936109939666154406184684700670467381236087727404889379887129315438442938383348040376305837767119223319174434538095094433776565026008260362713607616369977392393167194716567466774620578120257040499941270752170398105568963678731046562743411903916714399033630564353655434368785569449061774010514309323471522452448487367941366460753503463006674395964199328161903642393481985616768935072224226998354295654596858617717421788415045852468299114182887680902002924770592662338777993212201780350490622273577304924735999658541327822629251472190630128987513652202442556953953587253462918070684805684340314067866418720060647492934912229139935287873075691643610394932220347935100632311592470744904321807930281067215588232529784437383836855855081600687536239504801066901453473781446475398279341476186934570234929643134738931742226840102434693676444086671010952239812347649389534015435675656802588760513559329133432113451981182585185464853617845872128335886134303847319134634616702496640418461688702952337141179865999691339000899868200446299486549837879542513703335534998664851464728095593004074776389036210100610106320132412580079217506726283404686749737991346279952952778778421690650477283305454826560356763541883219544515000953778444173003542157172680565163808485899585917679023192652450410423888673007330493985263760663087868312699141172458505292914049913909727236826286285364133369702577568338245072755620381316758371954598667522254502434570811797538131000606293784973707650223278111669533712275349100904207939986324828708335524901465355972959628962530697644969585734748365610485743466389348292701203566876493905977631660305942116298334806136302320942344537867268798205515339487197133808733445525636773317924956310870418261127924556645716880082054262320859490554949732853712687357217826289210125840525616028930514700375425757390808655389926844387145099103431291539667912647341384358684711607545446446969033850800826324572343302788608661186029203289178184073601475127169758711120292084174544607794305)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [412553494449969594825588140942959544810270103099207137313941285738668101841935,27584988290024277386234672928404510,32454242386275208690022663064138820,218009618266480426269407552288738948436,4605885061460609831171433650367525129581307108832202362350370454510854611415235466861736089741461334293329289,4605885061460609831171433650367525129581307108832202362350370454510854611415235466861735794593556154940503434,4605885061460609831171433650367525129581307108832202362350370454510854611415235456958214151946764672601011595,4605885061460609831171433650367525129581307108832202362350370454510854610085926272104090380268238772994422156,562241828791578348531669146773379532419593152933618452435347955872907056895175443724306601145864957310349,562241828791578348531669146773379532419593152933618452435347955872907056895254676724590215307028494136718,562241828791578348531669124541299061530390812327906669834709195188241610146780775761377002757347212375439,4605885061460609831171433650367525129581307107186697805029164412355928990982539141739650060825954825783063952,4605902983247571205364168515163282088584821470853045694565737799690377779469037262329411834881533405296702865,4605885061460609831171433650367525129581307103895688690386752328045990625867675862595037727731975951057270162,562241828991965658061272281263506512619669344859202561598879582918510088772214190737368592048638300108179,35369046628511342310775676877191363641737710416651036305189993024882878839612217526713866310769931240995137487642335008372116,68633035741159466373494757130450364583581117306918654171800743169994183235967798923750108393820501397,68633035741159466373494768893234806203563617301467096244549311019641974718651761943320115059923989911,189495392726732880172233348364775413106856495784606315955535450655267513916813506710189465,270800010159297694762496450066087427906580610080818928356884403988581224418944736024121784074735852846818199384502330783824983458,12716820535145469958912715370438553466786195203363179540477532219661622700131440738739953072190888,104176193823911689903412964314632629999912511105951168622602854971972350223323604355439063833203815914,24735916253149195247697890437077195555954866622936727628893645501514914728528647141505331774340650759092689646259029460429673868825779480208241629005477562830439333193784079871]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 19509267287602184773288841100133504883367829343562921994757014839393080049811297753364608089973019114786697704599325116933831782021095358386381243923922739520860900396674719083485729685835715868202228745232790463903356956494184454056423232789608214498180523515655289142941599810930085472500796988308175903807487348049315438847826139331614030602291965464807390748370870709591859832954469138373949601775853698757475230835219844067687305688995617912843461053200041778139379370449022646670479975752723607797018110661023468895846705528612585385493426221780309327294102820172626377986018509081872495730128467476400278203589300084505170192975972707307245562315403528310582360135096534394617248283143373549438044772449821100880373996978176508580011481727957592348772827882175176922056837298667850950026509942889833917838232717683488015646870316798735595863363599660609105345410111495246063164918931911100477199000264002147855673194560237441294471862763750400462623298317127735034839800512860592388317963070085361263098150898999374782419199901479971529836104281030869403215505536175459304120098726601300758347695354665883312494294790120865110142722490331461628696365108792044190125386607386417703936337174836419553611721884057783072479039038418430175817530135095780120298655124533082335274351929227071897261328514133833925502461770697726464540445880491326848299478008872343411321888993718730586200430872477637848254348095538981178678444836124746038525380143504917203451691238120820115757801153826239611555488596967026085008689067628923381894388582453743204403708716210393979424043500098816070213122254839735883480064655359344723340802785733399018985889942869429685374533628262508901378826217135766058931850950632551261768558029295938839077620124010103001227539177971316257038723272333857975840951212046584431598172056706297807685962461378292628303322507429661317718602816219753611246439874601173021597766463189263019248905088178349713317569546308182528763169482571419651939861464640945489270184377418261735046289777940169873540043539523136035715673218202966146882336718423544025519940916297854079256906220437107807548456432161874501550485323719601951718627001587249922387663658500402437414051965734903474034717739337992118083284844949979593879441874554309661917788411456832194639875843789384082548368584813233485137376454599031012693016674281017848498808844516187110386635559969040619487584299187531384292949421344525098838282478249400960246077964262611334493194539686582157190992954277017157133208491498013448561199146844186957134572011592770730956822961529343788907692155399814219927830856447825000890589905540416033607913066228252875725646855098382115357908890064126032130055424161566373110336739243420111483266081070777217117030839929356146362860232071633784217564187067460810994090393055766086329371991481004133267236410897171271474457223267976627484637181380)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [14352185609522416740746404195602830887915551352751010699127260706250785199628308562986117519390350,32453915531415669491225988136711839,562241828791578348531669146773379532419593152933618452435347955872907057057523860700452598726924192298656,4605885061460609831171433650367525129581307108832202362350370454510854611415235466844808914459391704642467489,566724052806737864362431123594402601503293724353663509869695988860700407347200981167616569677077885236898,70000401249181606558513520603288924365847060787823938700938620473772518716747942001668838150098761381,303082807343625028236126404740601099942,17363763156495040078185381939426986,24502240263406274219328813442119341,33055330551603519350125788587845274402836012793256986909140719387460931334651344488338516960762368941187293569355504937350831,4199315081582879372452476204722,265862475864986438501787129623377098420,16821920623785587313403280404529046473497210543095248964708699778024032312383121225522806872618678,1312278361224503810216120075756220161734328,68633035777843024576828553739079172424808345991538379412732341810924283147678547744458525595219900094,1365044001340517159638940207331308622347338445681342144,1377016622708908647876320646755112987670075187313129153,949720403719150532012271665640369150739136797172528972761058432660721119758146191092244516177083180889794,185632118034043789746068620364644018324389403572101,30506001937267399695855024682579846,68633035741159466373494768893234806203563617301467096244549311019641974718659018154604978246435059592,265862476033365629314187964871889926025,30505982130226771129770626296100746,68633035741159466373494768893234806203563617301467096244549311019641974718649344091680885801037707147,63734657411214934447054687016547553829257751771061516512166024776068714215079943293071313573642840811679273564065,15239595305951307068195944357846744271310608340697955229617079065387712676655154706357,2047306216728437410749738406804378434189238,101031632342183960543217971448179865528,562241828791578348531669050412649938983675177561584603094694740963470019795695267853856131612327748417465,562241828791578348531669050412649938983675177561584600101539387709780843314548730450023045627041332443066,54716253893360679486744511415665375818044054926422804208869442782901480421602216215089343826596355915710057265083,68633035741159466373494757130450391561631749650230761137213987796346387890736268343915184372343486396,68633035741159466373494757130450432004843161225343929969615442181430184647069004436789511452664903613,591086612880514119168659411619046401984679323304432555035288848458020755407479390449150394817992379724621602573367230,562241828658181027496422591451249302417084194691927070938766136638932205407014658646573511876306794985407,249907196170496579608911725620235089856,1419778165224865881899322711295536381136725513188071742703477716195874261839957368095473931269405519439809889266757326401789313005514,2532120711931632007667781058039013927408626643057570502350651359123425058975951129022340063906124630781773768683698632657,562241828791708732760419430359178221325222516810512541371754980044963139689176099337086328155105269397463,137805173750050038755277762498565404189505398906075384919270638355730373110836684852458663719626880985,1022711928802361816049882323075666549873286959710703934529347449351658986363140367389798447066,1782784790156631256250768799709,14604840400850559501437073403688927,329669314529129430118718044039682734048,124842764746353108496512650117321714470164833463988757933100494539251227637539265868576737,7780109547267281158244529727811399515294283072285823903292178960458523170438118307538489197720449663482574818,22123733201684182327859292129777411149814839269,7780109547267281158244529667102996633240128283001628022535725042005479496606025891303978229536366057876469735,1393964741803854533537697172403905852880873,4496487189458531811587967268842,14604483842678171126063670352787435,562241828791578348531669146773379532419593152933618452435347955872907057057523860700157450821744839473132,562241828791578348531669146773379532419593152933618452435347955872907057057523859489903267457832518268909,562241828791578348531669146773379532419593152933618452435347955872907056895254662215414308566425103611886,562241828791578348531669146773379532419593152732751196902974171430167113157048235075640624339897777502191,562241828791578348531669146773379532419593152331016685838226602544676590071737776195683064147761684396016,24989711416483701318750100011530225,8378056120747733769725683981781030997974252945032802852740239015425036432727381279518649571457010,239227716308411518257696302527883096593134654947726706635984746457083197956596652090865651,70000401249177129495815005597907765107832100960829465090159110388523291488615329610479701204710569972,14619183992991966561939770890111815255124270400247386150016890645633052251835185490532141984397301,4605885061461677975443982922675544443659384145992347915715502276888242613916937841895365738174351353049102326,1022711927891506034075583710348697731431796488175822345146458282810004184162820849333539715063,4605885061461110554994723623777083659455965094802794959313736009453313043466600308660325887732696957359077368,30505982130228394461267909293127673,30506011840787271275027465076652026,131243488333444019112381433782040909428112807045023781923439656589333705853322928396046083907952064507,562241828791639472045254348605601032648433239111448621209733651751650021877940455126040084716404529543164,2020864531288615866995304011539248306075821388731412988077917267392946920912952983640265471997,4605885061460609831171433650367525130023167182709656693728900037820346731275743827394142844577814431834159102,265862476112614344157807662307259987967]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1182527029087834912354739279244708466061616442430040399366902364652899508718608239476461671897833442947823164835810718194270528321046997954008960843460603360020932865396190874930908313036870362028451035425159196365302452389571393543078153535527223580727864856610637866312036158873663625411805949692625023503287911447026465756228364786251945592633510789693944976995761166273967465552503904841437825929358010396168023633715426249998121381188062316746367397197936826300939259504424145942708167662989948307774863843172427110441253665556236793593184520416720701890370586336090261395848262902114269416315322711561521469911638864366940227652042140616901848484871205635150275732971084587409748347493350726667541848447089974428556611398897122281407117217935743370765685448907791014045376915603293435417738710590723547925339344249054825951174318862575086706496495053169996993528382933256768022793885511975224005750973651843751633264798912269347634136736759552603004948377335226702571049900239365840670961904148211695339665692263625913644747278584504070423260874344029310246886644733835579457158296293451024384803774188695463533815228419454164526076588471600532554772602974912202456774494866288048156889772158330711099941703967989595852697184724770209936556959363908492727779760071349369242999074531926330461346624357554984329454782801654485222941845331972051315445266254227591822197967099837210781277553220195462180303987561645729718221680998546913557192544148936027979567317675332889587561293354570055068082896386337647168087781723962221861428644510312086808291651523815367249433541503212950348875577408936115780772191553388600899274466126606116695758415949419750859824395775381067136443670102915570418888762284898956698631286665848932300476851877894797286782779970047152536384695594292192062056249707993668755547174228806101374120131279449184594507274379183750352473254441906982133959254947915890662945170180025543370238803790138695421864559192893751079967667618941107379797507605132952149355415736504086223787257888282903445531145623368784760076791528636853934550607353271953370812095432020227664546547876073263216095978761485939769978997925741852701833260338655678509044646213707517889835611979659419240090400386739459770718830816831750765800542934118007661455495660297060048306049384986015509742179066198722504600187529412976069342273209374689316336579948862158198742906219471744993911072574805275332124150581157631177141592815284944053965390717013426711973604218255224269101126148604859354831594462229717105766462434849749119667397205655152423541375074005622258441321353788195710194233088998737839998049425365598242578560484531125245767870210616047629102742537947965923581602036023860286144523647345170602557398230170137827703817933475948245437980583563366452365469387574407669624842576725667959873594297854090488977419240417372840030869590872440883314359781586777606578522330632606873392213631556481921155200408085951861892670478303421467387082681247341113238433977581239312469143265473198691837434590408060652243689750501929695445091891129228836522495022013708401386895829004528597401509782096511576219299066945324)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [265862476033364420388494451030402545665,8544970855612442543175024041961140711564031640151924576497095533842171960505007681664498928826370,160190229641663062770522470176761591811,527039865084161494832868529516329819585944867382214014309495583547396642559948824744133129439663235465764322637101061,115932666469622867677279256059836325088993252792889920871562061257702744305612070257790466533512820742,37731428802841881310192538993132644706881241308355635536506377033602439961574840669153714592924148243283260323847,3377180221292450615867723593737,124843250517356634380042647682841427099246139830678063720076452757606623640026362503346186,137805173750050038755277754356050530902207811257766009753022336070703921093125998998280542051419404299,8378056120748340913051815118922983965950032923963862838344182050909325142336313499421726593890316,981076830276550444788971052621880814302178373382498445636553440699130080662499269454430519803369654171661,137805173750050038755277762500111395366248565010277871067982779338708772204761447867668423303118305294,1022711928802124654851996821244539991358261941354613967364286841667029641132427885224799614991,1022715908602539746606176923086084962512522459914260514784654465929246623406866642915710580752,124842764746353107833945000828240320947134972935182803647055226171049221298156495588931601,124842764746353107833945000825428130329824432244540902518353322806741490259384698251884562,981076830109619403691140379215181240803631859038915562940582115938285856863021150482862742700713155082259,981076830276550444788971052621880814234766988182720597707590818197303102524871529247019653541567188285460,1022711929045210241727079558023383762984003654986251341116365622012749468234416017587128350741,1022715908602539750226004847050799857746303214561314824086212099653170963858507347813965346838,1022711928802124654851775776618776147220431414059346839487994976877976727252946774930273450007,1022711928802287701874329165297325846072423066904150520962226256061158109866826362858820974616,124842764746353108496607021452804842050724660489137074737343533685297383529393123567450137,124842764746353108496512650118125771985547797869349794466935234246253576851530330029537306,124842764746353108496512653411947028205413115161486593243233278766139163357809944188532763,1022711929045210241727079584989912448363928273821886304866225697669824834237522818144133036060,119760355270590190075410600417145741690236850334486684235924944452570294927955659369801115319316625438,149835052703757065342495375659897186685881094096385594498904139979724020273033722918878793321637066783,1128901350458895099785243488037325299787928333585090715972927807908722428193020761681373930402654552438816,981076830276550444788971052621880814234748884016611665928591180240874260615184789273472450762462409635873,981076830276550444790306659717367136562705104767974977931140067272280033089376395224102789907789645985826,68633035741170409488221304038865674966780171222399738522803665631914527173227016847786018322560170019,981076830276550444788971008154099823460780615571501858639192489200278566991838743339247521339267547772964,68633035741170906932874519589615897281494687219709770644104890420390687715442185615964548681261234214,309095714189263389559958276549581453199095581415674343953867341687704692280120502647196741752058818453262451072940071,139445611793637297395000287087064928623247557583845094441891855932531586851880632323879993933887027240,8378056120748948100830347615892957397315297162048669339015688502951752068545911079667422940215339,119760355246145758359396771001200272064210852026705247357185536013444081053295943090712954410459314220,8378056120748401562157386576149159563004772569514268888534630655490335553137104827518598737147950,1113221769898130239382964952124580233129087609481549372198685415283341574054236053240151567549806906816559,10202055287210871342682300906771028672605955797213712942938704472951947402089650147330262020642836391607253040,8378056120748948100830347615892957397315591401192515589676493305580964927909165877578882191833137,137805173750051531271399673073901908259446999942735307929281779132752795021107517283607067747030251570,1022715908602539746603747333120839199479845482022668592449695411620463333561840137220403607603,81320544271022663026575062605548448944868395738975211262765267732474079558987364535550198782191700310224596482101,2582558973801262989421764883012903681603179722716312036486491987425713102707834653889181468867492718692756841218246293558,173312598944797438870721047008787520234179064729295846744794940446502914641012571406935025080326812267236750061182030379835570231,949720403719150532012757429208777202428223733352176709127652601865044042461246901179557336350688509278264,119760355270590190075410600417697975775894984931531674372086785791912310157171440085058293862213204025,8378056120748947997080635659257646297795670074335650048264048508985372284244977908751303845197882,1128899983360409917483235430388247791079976785689743252287075457520694396446292187299545497425029944686651,949720403719150532012271665643083800826227234037240555091118286100430194121498771742459739276490666260540,25068854890573841445322077370109473399013095819891190654158426869791307841,68633035761546737798195514043850175815521068890881753292063960930488721349397344648892607612433053763,14604483795529473811182399405537350,213366908015073662082338928769797096227872998508186345907968897979095140640196610662873159,139445611761043229803939287583848908794215280517687861817778724708575059872815104515274569529396672584,981076830276550444788970978504991604733515902924175966351420106391742648840169234755222289108241486035020,184603954277187621666554089445735562308293186668907814591924952547912800533833744795303091980754898551199219578394902059147416563005689804892,2700651025596312709157696959761370859452509,34239015205649089571513020943808606,4418412956075095855569993391453381352575311346375082569559356986977268613866933958596116290033718936026489185726493735007,36197192531414243148590798743492881806264333124719308774809598666169203791289737082208691454342823528068554417475641048938592,68633302796592874939600937035909168232781929768612693637627034575071713636352935184507123352545114209,150884010959537561507042364116436400227,1377623212093745731061033737145706190223460,329669314529129426577015239489002944614,329669314529129426577015239489002944615,68633035680048885196024415515401524656781478548460107726359998659882850999540643346445448280332056681,169927165883054849009988656824383331350133752463552293724864998580437160929486432072956936770503283156688610694574792812989528176,921994162525817172495289437165771168813380241560647794,4605885061461677926555119490647878371781097445480530419844561868099712016296145047072628915111105899717474422,11672683393461264357123757321851736310028610077926315538551,109370914295270350277345410903325869192385952058800097844909925968584554057169699167636496677815728259,329668097495405808169793517318850492549,3675935692758930265552288918200469263087586774487190273870027899272854250746034314,1487690295920419716705034289109653507845692311258806421,3733810924949907868757052733603,186107578291811276926653926954580031666,2282656509255667470402198168494230362404325216364379561973430481555718933988882611,3774540646288784102621278218316855011578319207369169770806459404236981,309096766593216797810774773757795010527301216349328883596461502570519078405761476281188311678620623460827305819093176,167500090717001508960180809001096460475,309096766593216797810774773755307969253036908081837951997151266050286358655471361688382187236015384026211139492886717,311559842900667345337889123912681926491800658399302273541576741617797071284186457606356026589639938916211971248470216,539375988949505290961272713552167149419421308047769950077087711888897436996280519473936472660004352137297737229121738,142243947263026729829415703542148905164,70000468039519683165606267488027172705469815308102008375771423890703726182206561197892632712600631501,20446788480475573051190888460499150,780530556026401961239453055584588071113028471409686722953035090068629280375851504768860769340440260676942679469072553911318626789502202807433426,37731410423493519195583679187217299600603437541666531788547262821846274266635681118090088210972364337696615807190,8411471665867021508964251645358222797949884557092686230083693562839463821580361373833565093509338,142239728511918393903667280957626136795,164841634725438930769290882655584008412,2495986956859019018728628861205,2495986961581385501598274074952,18824324472458768444223766885677462,4418377247255299931312536155127594882471384894530647370828340171588454074837309194313910470601392380026178479336743614874,11403619071244403454761208604866426587319414734854480953109450082960100144712775610449301833929546333497612473008120230486486236474227113,6917754067654847257366767489377867595293954230894924713968412134040461581537167322301502954932538575610296748,60127332722450723497292930982284644926825022705561670142451307883347306632821706271089382962775432833687345019310,591067824484807961719074665061568394167581690055341779199693757181907374512077423790479807800512900145801817646807474,111085502306703273873550976869644352054678721062975520580581814,20446689344920370923777937675958712,2532112090637858459788465778913589607937330857767886054564035992683983724771884956586202701809835945292928857700854512067,249915309659224616934046468297003416004,591067974846592908069113773682860755555908782971502363528952179297959129456162193833007727003224666048726761509861834,17363525407933838243456353330575820,457051406250642589086901496378222403424404192589603759545412195508790176280368919902371837563011683923156901607431544246319565250373436411245115355580871355405577599487]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 41912636626254853229076342075192291293608303656359686133046215549748136130672279019239768072323878437273206035231067996307034456052233521266049282666478788393769036089473738539789954981077819720452588343492628102689749261384674565868513581070920996550530249650855404551375142919336165639306100245694578517549618969159092775871945302627387927237435046226389690635019958961243126864524679445639540623200874170542806115108880776065832590266005659784758307137201035743523401966582635365157173161341797322808876349339286714559682567459688933795390441879569953397288618266035960676541143911333394597713910729208998498370637593819783667594246402637026836051372472830087893998266701999057087599198184376163864973120279059185691803283512973470729205171120436650519819608994880358663012137145525418201810241069461206916113064708683783058191774706885040428550107072028777563781178695758873691069129741690116507574965191766819331965968019860573450583388141269722635593904646963375434905641640523820628217781666827698522694151361187466629093113313418315334045556729191616718218473479599706785025122192112180495674593282855989006186126017257800141888262904193826242368125102587682166952864070396099331925547661855968152490230783596352126272176249992297544209305261014391806254471815702109950066511999420045253481758461853316053553806304851026057758230236584331039713858015355846672612249903416156177108387763977029662413558779338381717557732251430271934028836851048668347499124499275274756905416513698561291798813916383477176712328072346581390846166632583504219874370779095779039188288639906239818236296896248881457157224405006106070712908384356525372576567711158229246355658043419031870841757208523005876799216294935782222418428421347412455341761780241380721868019062669462499879954651344100963425313708676628576640921366461650127629235663257786566114633587840219431413124054604744248525730125677896306569577300104687776989002252143516140562751656631935507652021168521392858855150675290626454895405081828536151218715713030111338023981443322736959342877752181527365274596934145992843922424570323557636431227689634862555681442838547397739708057934980445244138704995420828711810590729813177975224280357271501151756009292831088191038064571925702825895792739516146471852668295694935286290939532686919131896164674783627663230361630929843123498997089603552224592405365498182323119165179783240228632901440823893221341721696793012576146858834341695046204964147033755452572809755435987048363044331520459317976452183152111863950561232064511275437764474573265489623994361507344929574683256722618159835107209441297828191404357083541411126310665415485706646338661019859220390693530987015972087017387993652283040221236277813248256711483923234307264786104027248055250670395808339891892889691985308763298140311777645690123657604211270874568419777191331458773056378652100259258962714255392209771336958626102204660087927561012424583644931185518758181341369671978450986939441095184883580774526953961404959220560626024387384435929728905903565468428864304378627148102166075825658260029589056594723408204041840519886832445319648967779252608160408405385394706495499828773808038807576203733197348496082171718439381032066633858121016242303425424735582947583331245291262010334464850367851252397135958633795742101333790644067302687822)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [131243588457836327905041546048683386125868179046798267391538247856909072519872574363571866234299890219,981076830276550444788971052621880814234748885221815199122833886897345829871056741165124696099557036112504,1075146109514767816506854915244854772331712756668533582704350711823610468022205291147405339681185488550790,30506001937267399695855024682089351,8807596929144977952824154858601821474401056240296781374307903891167578042067143383847922286227891624725298100,13462162264356356295491588559295170182942947560924542942147,591067974846592908069113773681866291267595166446099301533583764007984045532263638619070007400171331036812724999928812,270789433243610908381092056246506872992257478894716040293714484062614977088038048674647312195697156590343620411533675947031542783]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1646507844749693995085425568775928409655262709436676701583921097780926567567671236292056880412493364924740001553704798415979113325486674309324668682008705580977538972721411351782155319943070198280672934006454781377040430810620779796984306680002523548326093709606300543056729291309014486957217525715005205343977662347465181529664741170976342529644248681112354584172726779295833266319553981798602675528061876919797537251408793992319897570123416564688582113837030303235074921865830531441931265050455733975681660034456862754967415167568812083952900541709092764420955246644089298911348824186741082074689958350683313465016706066904329010216482655847331836391111888911419927392134609095074298265780095049546705841128708320321478928739904163945118831528058498370719621555871219334035632510190123881332082654359759029387921000551486891685350739779238742422058037605747446665498818646471465418010044694633936288823367108871860706007855205061015932951496585457969094116455502928921165770818338734341658266600887075302851168989408247502546097588026974315123518479159590098042662190860992461495478867538069226058397433645569102744412284466017143617466121786027399975172884752696124941007353042929942843326995544784775136636627890293413423799488728868115032560320966307550531423722311916017101625050355251571630760765986541829505785602183204982278421671194497674921035696519310291591741901639113550426763618207340544228163205503527807509490424590989873412524175079863213778347238410453998057106495258040414757538154256471373673329713852756129759091086248385161856402688531048456869364551433360445457558164311368757015176411579295722152950420246223896111919851638216406750685182858265666198136456373223681903883979534233988170268284225887132920716604670747846122668264323626198080824972923293200291612519393666532747491362547661023962819345899863366433242986152286682466306447118470408743173216637708824785805372211271284827922012454462255933484883134551414255813468627506482688781251886579076193954514542482960837238544383198058667307819866113451312279338769047659990340257050187859973104478563935615556051375950046943398527878841607630006471694777695791127379554986176005416863921096874561541846408937023943634873924616361618910355169896744475218787417183743002338170341835606011773797756494946132615492352756221333835989507645458812260670072136565260896351960251943841135946787390693953704242101442634232152938263145596891277008845258799451287297336352534621400817127216715598776421735433631954206642007717552932439518022939595805425183190936669944693014522793330845067956923225000612448717331514024564008425832676275769704776986974682995682508730709576560307274860645998271853152350081120931425162721071758717021829922152080145810419355924684493527224968405217022243453513620171184633096231879558030905328282993704634897348874700991474172000724864393252437943982374257972886822567255088717)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4035074530224983919045165886408264499253042336707728471192611907887701932903190635373225653956154797485835448630170991656,95279608889941645659112921824290536024538514567499894766510657494391133666626064008310391436586646543112391048480058545836620212896698318079,620639019459924111832326488585687666167913339100462862549402148553883046550442167209992091491818768682651642050493711,317600057990391051265617410519289602249345714013717424678660848915,2532112090638408984577814527194595302697677586533547455171630820489490996727853789235539226266661708669018405157187206501,186107578291811276926653962143515524454,10397575288190847131076169622473347609645945566825401695591,20446451660432828130740964298636648,124842764746382057623276645828152392705921771475685523517708290806836718468842288488496490,4418377247706220113929541515800261298454113707705513688071824253355756535135774439186039550774704598037481033348203789691,15239595305952190640008040219340054790729562778563837676569811198839922125825657388474,1393964740424581352219520501533697899511228,2177945403665123232398941996103220754660799,42090488968368552053610663728115287055701812583545924285437004580311696584663868827493396859476095303531605638594,20446689416254077830765363451805126,135595860172772943840572857128925052359,18418458369084174988650424722406856,136261529301675196701443764707153165771,2079954052906029385148098387512313467354572,5189580060463581529284158045645,92410021268093851146496558669613668811608917311941246424858062,32453915531415669491225988673584591,265865153628366513721258765711646932433,265865153430296107435597939323194326483,2532112090638280535211382069422496857710237312002567066950372444121356852078318468956819331842395395982747741530588986836,7405347736728834480890330171887202049926543751121138204119,2426604204233760614700729320974309402835461670030987796132722735431134,8337757599580338561630962881234107154591033665536510836191,239227716308411518257696302527883096593138674077229366619009806590373167734900705905360356,20743062257593163840095260339537220378342617145461717245090259611812570376740902810089223481652251256601537119823069704633839,167494411335282802206633074913817673201,4418377247255299931312536155152041303723200222082473376879911580365006401922830262556085590046784807010207626945758346738,22717140643576434861454300935831027,51427020059479295361082322802189792308346157277496594935791092,299846661559386112420265461,36195638936167185248842833627488648082017339984482755362782788802871948635524577205534679066407295790662704113410606685601271,11280364529152876603538307568721428219628953109842461474296,38483164279607076302120222444543012000267278475216214937361790150012850835807890018789363981795883492791220813311]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5339099566908442559546109047341764383969590628946235474629493095739181732449863331572618086184989659383275119792543045417748866897489640762933607294334536227076875105403031304742715908120478663117866212945633336216113947397679219419396194240705112335480497487632309094673893420725151578569227261778571860888622188154146615368386762988124204454579538828381548317485557086539188406458371258917234647657788022555597135514416351252229664038225570836302863177481050567266453679560473238299391617152226816757373478565614862652736140942658783218186995179592481974871973735369203228696925220516466008326194664594175324761426869715073053910008986474165065660071602072523508460679640327168344471823585004458663793635812814817121164074282210543595524230949040776744852832895575439839294509842634665234072971987280915469880233811185575054047427991466647629473443218273366180930212456406937009409302525915901614642396190849220671678072215621609254549355029952967766344135285468096436080413677213766903008833934126000028457777082566194809545068234047897495018346471508377266327233603833054471379933689700908082197512665261801365944129349412825381507890723922627433179308111114153808170528204035527637177692590331510805226881918928010247289268340458736508391370116723263415207554386415213996090753468311939113730442704663676981854003210912650398699083795540095271804562009874356898646130211083244892033333915322239776855845537158096466642902955877764049731111759407292163803167698027549766762552483748220760853175032373001413767857255438906256805172220638937921947432359218582028520020057993615260223267194958856077199790583819101493132204269785261848865778881343005877183136590805376442014397557344119733699894186890964211172209653720191954467851843114308920725339052794109206415476743789823206628088809243437072083858481965777434321272319236723745920548806405807443366703357690178932974975804583743799934805908802407175480909147519460951642247985365655373868394059374975127709513663973271321763123874478106871608047812508203083409776252382809611694741880890056019346580878678266769281876568843403335398334802440580946412430443691366843695918805796771744335975199252539365889607521695759542365356631024648422529987940362115684690842101863744685795524809113546505059302157692234964334664496556174879531940776726131638302787846707247989058572847107733851941406253218542969040703683182353445130633931141848412194787780980791211785229094897807418212940514320300529131192446335409031420893617705778242270971784042455872773224566897771607738932125104575432800109230471444456778531047514943075167419596809103736345212365760803417284764234805844921390854412344300192294585567237585214336166096998958960129638766448016971958696517714742930034004493123911458122181254208827756237545074726777258642516490930024628073817094577516054701067466539820991797262471472882638619595341714957780301983081267724734522384007944649262126065293671174614535654938964284514545899355668984410761827678720238816112)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [68302910255762133496929848583906420949148474019813031615315465,57290604844064401158992996976325930898878543868407790895224246636767111365417285750594880677324266174640319125980602809164967747713096726256877714914831,265865153430296107435435792142007025170,980079686164579918825604768845367624187412,1393932171823636113111705911178231193943573,148112887694531367896106134106717269118988213489623451953969348118,562241828791704651227828954124264868575209236316318345851446571875430113767697907460880336530310235799069,39665940686388717034967962320558357671823193807750916278757770851262939757753976641699374555640208064492020503538518278127141,29202602088429140412316443179673229564591498836014024041871531559164998907854814985770,8378056120747733769725683981969753917260654349410392794490508439811881871042354345740353627340332,22717140643577763027027608023547437,142243947253115953451115486177566408239,5137999141646551764356770474623448126916725168889883335624634348182580149495101175220246476040422338383167024,8825944918346304865514918159174055251378058711381538149877126549971237756299524477221239936327376154921123377,591101042362861062645341774670926617799216474866934018408378725499903042720634886162031407499371542535248632210374194,329669314529122172579159477174830382644,4842299739487478001083215797859015106605695342000145130469512720153425930043531790857023929889460544276658269709886668341,492562808865354482305318101368196350006474894396773256116947808218728859608851508329055582195595108993869911181868598,296216333524628981286709986070318296650187530247880955257130434103,4035074530225038983169651927227206348002442967926878284795697788270224579008674379723900588268370144858526305966205976123,11630811632072954792372182839879215823307924141539021860348586235394768966626454707347506946684987571775984384115567755319552107733958206,3179414689765478105579896528229815296600702040474915736603216022893221812294401600,1751975782412404387298145029925283746982662272607407275328449543748410955500625306589784981057,309095714189191706517146701527537793937662458223618903145023851310435616773382297628475478243882791367633977626181187,270789267878732335676456020574980663441078013652755677356284449687434127806474513543988311553843204918672194103914751817194520134,373555047669616959174306353481255075281180106984527824336709598791,32453915531416555043027917252083272,371665995657036311781539382999273355721164787846663326106182926704515497853741133553641675845749254303080301510131745804077088332,69180182227383500995509772423075208623331815452213825030171222442777744361349138376453947523919789645,562241828791578348531669146773379532419593152933618452435347955872912374699693560390915998562746613481038,15239595305951307041224475542595754214665351810486688552979953435637244169503369182799,329669314529129426134077164949878619728,15239595305951307041224475542595754214665351810486688552979959480266342242649242714105,1484751216127654703496871590113980717135990679753211899,124842764746381152113980695730699245059976840001824681647687389386321881618660358353338367]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 22764570175423235014560391845865687115153532668420325403939005157487634909165459915954723062513458314968550308935998557999539949001400831796300014316925574150784860723975815144609017585830641453295911788991808680415147984716456255433836816428038480633544144117601737894183019292737923423519049234732084693282394089162014172643569793670356718864621866629284221947264140594340613545691950908490412756519840047985583004952238028805895962436276402341351174134652477053610556995765974410758601574709013331698318379556107838848403451704635746748586953518933042264615098848566154853007626078865317727201190085400803126594781634895367784912032010693901222754282029382565971438359267456513673055916876683849320957674409903431318352448616691744389713621476249020794287320462986807831973738367172795083441295705995923941807002352735733124469412964377275198497850245710829286940438164451801088982808983124057539492811700531592133701654192697907903195869643702144949348416726033930287544393622210010631098971547120823040612186509763546411864231206846013888387622343953388654766354017030229041145532239398720419121230108590253346189438583488143653227500425926104259399798678244790059920781502147410385257604755684470687209051620008705789652309967647984381882522729534589632109510180552086857370042475192697130625052715501589086304816973298339290314914216834832945872135678453117665584363047255730102155939423708896574367213941946668997982992924801862848198412342515030695097993174121216354299056629564643931811809157786823190080530874732996771856077257811736800425046980201698065495785338408134038010879843371096128426437491470491306981712410733470705078067524002408302103325475105452526456529683596020784959037134150132336284042062200769454332891855554033645104154188659696516054513901525584245214251970701693325454022863784578006406066869526567666089364925783056696330223141901136387181690387713032056991009370233913588867540358230337660091295743862148345133916039572881317012734884848325307846138858552735421402514614561981368473949211432872064187180301929722080999216221777931735842361170779948869938265901649905357274709314498486823828752420537170725101094435318454588860123710926600018294718920298449636620310672042381657731447994672379724053648952478519842308064175105898290148816382904463135501557776809999118933791702130933887676591437810454664972577983921967923650799155062281265658583797069029024920226954703699644963896615558891522561207092801075748343253545847927261264409919043959728584839458395119768309115926996145894819177123731126671821296453601436912373528630593839651801080862078943776702149563661309483150820246798543480590537411637569501902841196553542219953400041420344222162372827527513668650824645546965195028036665603352716490824758528869390353940853479283227019082429034642847753282404693007791032569403716171349727485980952109748001919060831340915183920634421947627701699475557862356347342541902467955692001886396050768257281311965907204812629938035193010167889316387153780706926896108793272149978082222449540223057293470)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1393961418734241405017448208617696999653482,1629756111055705090298663349189123474611888428453096856336217386124670174323141247377982636141,93239940199996630281550453177608636377449303548573308066447305564202883065987846898066128649307930749,895967897272370863840242457876753297986785533649016503038200170377603131804137608738798729347414196600962,284473939940949751798028123926252896389,315253780981586047818986477386163065343513324630041008428602084875056378375508246294468701106795246729800425670819997,15239595305954730482663659146813830780886880723930339684671569901092221934740015530315,13350962061768336055262487889427880464181645009442091938340561944801082297668854301690924016091470,70000401249160219412988771125822005919152848116160892771016685674113370641388171984526636413606183249,1022711928802124654851775722659384676790122172355388446898061442200304391161696310907449229650,1022711928802124654851775722659384676569403900162104955912288327470281303600024861187695034708,878048571969440410004890868751723392112991080021934575011002925339209887929674273815763940125948032172373,1093064067452190253175557517735764674417951529776811939737103313269636466062512933250900001495481158058326,124842764746353107281710903644944418526538562031528734685422184008076227515355368672837975,124842764746353107281710903644944418553481710224975848183458347901711428207937943496671576,1022711928802124654851775722659384676569421861652476856804772643163055631729086580036108140889,1166975643710377153166800922933289919265960884172149455962334365355432554889001411957515746746012067283292,1175934622679088370009030692055563696378447466161088054101934321759287722373722055739039256719098495746397,37731410423485589577197870002810476762862399776228692935631774744080350602143752908434289586054103831818023321951,102809162120922307450680150421248229859099152674634326611683621280253810670760557718804727812205953377,12549946547964148858725604299468778058369462768880701496363257166025075938960633589375964308160866,562241828791578348531669050412649386668688284852644043061521017657106441028279762154068039349961199042916,68633035741159466373494768893234806203563617276947167590695089285908422304062321066238756498410946920,68633035741175382234918178848854961059394354576318277932113992187567125336304111459928950717196386665,9379340795001160779654696293631028161518352459629759055581197094111328114469690564691984763699562,2532112090637858459788465344943442225698929875128264285976536738168977350499866013753224993474628322565961564661395603819,68633035741159466373494768893234806203563617227907310282986645818441317415444177783627358150651396460,76562153423526164358210123695836773466631386638012563238700804690326991635265537412290440490026910061,566471782318890184046562794295650018652749063564766045632254444745135487916070903870939370931095659531660321718649198,2532112090637858459788465344943443220345402692892186734008397073163143087160798537067633404072005145816615264077587005808,37731410423485315736956384463810765861531061794875354387820294349418410245205190047555289737021785790803278414193,2532112090637858459788465344943441230384568279405060666453347462383290061681263755111507103648987480017519162160465428851,371894164888896382881620397323102506917009672994932035688274784904533327996146760049311447621504643264205420553683316,6993482036628955219603637326211661486679509749561497912014678544527235274098789764476914145156649939879311891421856179975643135764862794069589475702,562241828791578348531669050412649386668689930960048330151223068171862119585888731069274110441821365715319,68633035741159466373494768893234806203563617301467096244549311019641974738467268004138582453080146298,8378084646215263347131309919121000252670998697675113972100949877093622397811230683454876172796286,1392043343244261102626354124601476323468721642114430225741368600806362886538901353208536456501052438733674737744360084954046861001089,8544970855612442565417962119549478193073619904407617915984778115631503218277193583839494180815238,1885637445331994642640087644692460747703396294407862654954595541758523329494333331550124447456462857374389519300756776725472597885320,2426604204233760614700729454887676933122151067830122019008256434880905,2532112090637858459788465344943443220466901027142957575308414717402477642336189044482481283525555148757579106638415118730,1402496849561616949434225034560031980382149909063913817534994301962536256936181939907527029201295465294688096343649209501142880259610811620770187,89685657772224235904445137058542501658750403272420678650554597947307051772111941957756732311852925325,6269230275790780439072730460179042399725830591663685529195339189384521892525375031603717678783557616989371119520963995370992896648872552402163712430,309095714189258909249954448555776689372015295612523573696632923833018052008283180556208616787499323445936368283402672,23079880158034685638704805340372514877225768004427129567491727324542509633400138836539295144117679741179670743548579554426315149926318534,1022711928802124654851775897938534341102588176357234943804886552325569778289590179251859079635,142169428671699835068151662733001786353743114023698516489794193959106585960388544814853639376570837835369389552924679267717103378822712115670,68633302796592873603919728279542965012774421962098935016119141561698681973137739334958368186672726527]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5214324267868223878646499495284561074741983957438248861855312638496780327168087118548617909914130655204367179342223649321375085047839674325306679973402029384722857161583945114848497694882140319265247068833700599867718675921358086501796505144580635571582976385421844112083834052207381683580368966478613401473361518024113620201299415821227129756794744495086273065555560143069519843269868729673901079493220429092780994213145653570794282063777904215831474393416378292533240068180536764134737568439075605506748661721500942373257520421098444848220600423145989777022605286803379110708284375477234306955089291919940950845091114936451402764997525507356142125359564747905715594217268695099532613517573774620097425849273640208194522338095004961455433188062506337504599414273158953418889414500263158521508635377043110698800643307562475648360651810296616782302054913465445829304795521827663118037779047611113163066558174500076108981572217887249232843676172508432539335574062723826263693022990540454386126584942442507954646786489029704040425493178578853207666140443507684517013832507447525055400792916400257658405104731884817755504941610614950866816158979735392019663683409150495255408615100661838603697339246464188338140517304966793114692568766201899977688839273353042876843776277140558355574267844406803627196552872720932045358984741991714150676659488933713244280524101581651642296334770783299252709588913248936018939793882084121201523371262981489953182074496875510697069720719780684445455400317924288809054533222595918851806917273190130232178484310068686851903780153118137834330163851871890020999592385135994556804466199052479845061240859177015705089302241614026516377462879289779701812752620522225319538878314704443950961519314838413694645750773992389565263410503207193936864506616773646539227230330700833184622614403919904532010024466219518264238211982130626896720465802746607793526129682651079841143011996578823558498427939812529480226832007711280092550561446365352055218878329419438457803167461296014624191684045048967394923173569017108803201952743954902647193361752539160520346928432031944268989664568777300908016014478935486916469677266303204148689984989629651113573774671082085403360062012918047074312708344950659531602539997741159944756785496576944351073887200206723032171630709238218629374486476783889948864311006544970007614607421729632329499498092081223822679569036259726222012364591324228381571888534984691616020911202038799434647156848813825101992112028557411254485109045246241458305740824239156055199181299435375965188990621959980361612880577489439518306046462744693161724048269956339472782855936065153499879060137555632269036272546793145742289280451513111155260726523993869745770555024935000627351003460173517337534175255624773711039461338244956622818246471541853327480296156653630166526231041040581326790817146716638273862522447452543219169563119468664254856156246584109895855866811800444355205272714587413430529865983461786270705984321809104055720833661124725656740798392454241186629502496896760437149458486)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [124842764746353107281710925041324992810374533246732781226182440469429904576365986530312719,573443287033279424639532173833538162399761676754199141643009538513901815741528772039806410554694604800530,70000401249182601204964108095439670420822028800382471534664762048904376189290091911554531905673216533,1392043344236278850972894948757036814466787111345580404782558013197548343426035083009994706139923591026364845705907547676147993133653,74707140120277463770795701685217851148469768288052249378316693379394265139681804412583840684902504528976147497662,173312598944808520985063431620935828299001657122800012685665257422686037598219022314413575565708930138092686700544827634426692291,124843250517356634379975236296637312973655308285962510434225598390822835902650314515399670,491331496300184437853598315341974258144807119356184911887996571434942493255527627408599643905026515622849946820133883,127827311352621118340974462249275551660031896106728850070752222012558152789495655467959295]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 64136669662494354599725623519513241848756346600562481432013644180953747302149591489123512012435702421772854278518081318563361828434257800410316045031680797376687763538431337915683025180347780226849584201792379735098044825219282079756240141559759724406452858547172939236951783690542409231831702024045022380479373056323519455794494028372822459452731222520645155993891929157009244607998786270733108836733122535164511558892879577287480095499120284383680084017569373108165130888291442384913601752815771262439503222694908565409727371965863405781893661602585557047978299624034243579706237633720224078876813674679211251427095231181680615951093618306442286080259763229299619501573285325752788907789109727983972346720267875030931392619952057025098451653939768823955251466252526873991849070583099139116497619498306515915407598844025342336459109470178212074591738459958924666170256505787680814627831057612702147622156951250071783970585813649412713658449865970527950610143850349867838210504037541520314288999926315820380056050311457548100146196469460080030868311053083079513739388467580571047393509464388840729859605839200977024429652083019442149810599468093914341060844305515373228336406220146925280873691193068269625351454007036785283477728671390901062941529707428825409528799640384131145602751620179713180859072455466714333950748102450445753828205999566831282999533985554878785309681681027069713005928247134066922885968701226762063927508334526765000792645267612958115406292982844554134673842112421513180567807157118090073412728459932412933593978110666592622890029211902767449841641551490049837161263029313181155410454538098838355808008272748901681297116714847383080776177713476359632414460138083749064160375735527662213414328642674685417517359486101992769568422708417670628784700167541994134424909539956618652073863155344227451213926792090835933023021798067273657156899241408508103735122873134590191242242923857983213645129938688084084728870653720545082049451703197735595654510555202162585456399282426554631020182489859234981683684354156666674537980498551796501974044140597804577008799054018642218689001026560283585934142009728772307926374601286737254738791785116079696330067204696554571431015189669305148487916258815121023525739596060988982804913132597182268131592125693486022583859229461852384892959162026268855352122297793111867503942762162824503166032941560720940042063283936445402129735656775997581025963120303763725003840250835756882417573215626832958081973108261365387012545186399702097995038371955061757865461385598465736508809627252846164217112800508802892065128642803391825327422193106973211185399777547928511099198525830739857155595106576406228465283158548876911048752515948143025665983132958882641454831793351280524199757)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15239595305951307041224478154458578372479586255674115389218428915410834022262582134140,15239595305952632351774234815422450615104748508192794547544030103579452527375980545494,39667695992838612522676873211442584423310536223089563479427504790206523182695797726795859909415249970679827780491354036094463]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1141082396712391078788966283738477946547192044418138728168238213060615163955567722324466288922070441839857276981275262356332661996248512100545326374807533583039790279718111575265941856896151634583438858670515830942963135591463105492343511390641859032504532265562559043746775391836119762309496866051871861324473276031222015904922746950978167957140654483256594483778963641640858447239390352576703841293137889071953289722507654268824613949287129396072198496502665735260569912915502861555696629631893225225092716458283469441914369816910730954264197427885310817605551723918510915721462904018139992164702850345708620430832316764822476672039646890715476955931055242298894075854155429741464652123060110176370490027573382273988395525147301407553865645300448449615332914264220307771907734939513765944356814296588842825871767507903752826984712258717359663808811799385915226902984448398783745211035968908280901575261351865688544026022481096410545066196533595251696873016482394917869745022969767749811583485650507676714937854974980836752754927584048837583801641709950135496312612143102330832206692282250029329353798521282502395119208433304544133603931611339296375840366685714390657923117887911042488215405786676083289466689809020463684968736898386193608531760330132813146996012170155377419547962182076263229770506351942435421961385377745791885222337433076987404905224590137490176733659479771525825490515607668391436501582448853364683955957059908387396759977548733751158561380251123313804592648776659673184957986910194763338262761248981219417762742923360556208503096543447875267466721958858409717069387585798911615375336186746577208027534807398051498612848826242516012370810647634788498175391689320069064880907759506605037197658837847702288926239866580898917497961211090255742688491686448128721160004974312897590026966417248705179605153077046626525505043488544333025667167637976033633741735607445355173301125401399965510061848680360747278470210240310670017992830055088325498251504056715588050116209680623716822147095341227188608211300016884639827299064895372604306954268630973528001371317880776056000033053223411595348587146063413966335201219676240126062395697705864179292613037855101192635568199537350434073046856655751326759067421329554435933679497201331308617265862135022836550960474765035795324650072222186725581487016486927119971306296880312455514606055983519198392490155559355042279031290890017174587748987946549814555840128984284975290083959263059220733701741891045498553697748200664167229655411271721201441421515047365925500903184177106608463789019966365965510033820855447241569798498477357626510236331075307517717856824956672905721807819874588022540078521307167924372938293185894518306123029631036100389158568560042800241340507940348105385088315879955558620330449594418)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1860302161371009160305722112133270778157391578428550848752435426777564092871853670]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 103 s27 17920 (Replay.Compact.unpack 103 17920 79835209318104527872277839250564016240839976532092277008437498752093338572695508161282264468929042453238968753751614658284665488046370232326251882739019602507143617958725551414044700633661123523906617548483823525107220611275685545404144515092085884061078290697908862508771935401331453020207442901696738109646846025717092836732804294175987428351825108107567617145757392810955496273095872540141271781906474575286282632542422751120837017266552141245654525224322708901572080379493959697500787176328090372867890156981966126426707457654688104645657020)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036698475261225406626172840416013789519164258410546505230643975822573576 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))) 18022
  rw [show get s28 18022 = 3622036698475261225406626172840416013789519164258410546505230643975822573576 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036698475261225406626172840416013789519164258410546505230643975822573576)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = false)
    (b96 : f 96 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036698475261225406626172840416013789519164258410546505230643975822573576 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036698475261225406626172840416013789519164258410546505230643975822573576 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=79 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=173 ∨ z.val=180 ∨ z.val=193 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b65,b77,b86,b90,b96,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b42 : total t p u 42 = true := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    have eq : total t p u 86 = true ↔ (∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 21 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 21 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b90 : total t p u 90 = false := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b65 b77 b86 b90 b96 b113 b120 b125
