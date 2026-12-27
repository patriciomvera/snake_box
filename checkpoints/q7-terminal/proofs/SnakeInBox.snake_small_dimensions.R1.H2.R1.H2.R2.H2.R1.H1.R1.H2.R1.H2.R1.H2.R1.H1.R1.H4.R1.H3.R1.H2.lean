import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 57729259741193) (.fork (leaf 41233498071043) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 44531361898505) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 46732801155093) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 29140078370853) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 34637770711055)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747749031476021552104815771662) (leaf 4292911))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 30239992635415) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (leaf 66528439902263))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 66524279136309)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 35738221977645) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 44535388905541))) (.fork (.fork (leaf 47834058006599) (leaf 44535523123271)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 66527500640329) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 4243789) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 4211023) (leaf 44535523156041)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 44535523123217) (leaf 53331750412305))) (.fork (.fork (leaf 44535388905489) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 831958574674898568059919368264) (leaf 4309329))))) (.fork (.fork (.fork (leaf 4342097) (leaf 64327672045589)) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478836625522710) (leaf 53332287348821)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 67626072629275)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482793059)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (leaf 57731139264549))) (.fork (.fork (leaf 65427989127267) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 66527500509225) (leaf 891386950410734484999132217384))))) (.fork (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950115555052973120356392)) (.fork (leaf 4276585) (leaf 4391273))) (.fork (.fork (leaf 67627146567755) (leaf 68726792233005)) (.fork (leaf 4334095) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4391289) (leaf 69827377979499))) (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 70927023825015) (leaf 69827243728991))) (.fork (.fork (leaf 69827243532351) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841401)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 89619124215811) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 4456847)) (.fork (leaf 4571535) (.fork (leaf 88520417992721) (leaf 88520417943569)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 4571541) (leaf 100615985488007))) (.fork (.fork (leaf 118209782145159) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 102815008776219) (leaf 120407194820635)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4538781) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 122606218076303)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 4456865) (leaf 4489633))) (.fork (.fork (leaf 4522401) (leaf 4538785)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4456871))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4489643) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938543) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (leaf 134702591025301))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 105015642841143)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 105015642742839) (leaf 135802505322551))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 4424121) (leaf 4522425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4555199) (.fork (leaf 4571583) (leaf 106115557171361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288670369) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 119310502125705))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4506061)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 123709085556937)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 4473299) (leaf 121510599237781)) (.fork (leaf 134704738771141) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 122609976631495) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 4473303)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103053766861)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053652125) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))))) (.fork (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 1183547452611514839356069363806)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4587999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 123709890961569)) (.fork (leaf 141302345474209) (leaf 141302345441441))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129207986053219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 131407143526567)) (.fork (leaf 127008828350631) (.fork (leaf 1203352075904991068102371623014) (leaf 4473319)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507191861423)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4489711))) (.fork (.fork (leaf 4506095) (leaf 4588015)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4522485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588021) (leaf 136905775538359)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 135805189939383) (leaf 136905641238745)) (.fork (leaf 136905641238713) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4588027)) (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856)) (.fork (leaf 4588033) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1204243))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 8 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 99517546799151) (leaf 100617058443311))) (.fork (.fork (leaf 138000991215671) (leaf 138003138699351)) (.fork (leaf 11275427880) (.fork (leaf 12080734260) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 14362435670) (leaf 15033524320))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (.fork (leaf 10200743955) (leaf 11274616851)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12885426195) (leaf 1597459))) (.fork (.fork (leaf 13422362643) (leaf 13690830867)) (.fork (leaf 13825064979) (.fork (leaf 14227767315) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 16107044883)) (.fork (leaf 16643981331) (.fork (leaf 16912449555) (leaf 123155503644696)))) (.fork (.fork (leaf 136349643374616) (leaf 11275624488)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 8 0 25 0 (by decide)),(jointC h 8 0 26 0 (by decide))⟩,⟨(jointC h 8 0 31 0 (by decide)),(jointC h 8 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 8 0 35 0 (by decide)),(jointC h 8 0 37 0 (by decide))⟩,⟨(jointC h 8 0 38 0 (by decide)),⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 0 55 0 (by decide))⟩,⟨(jointC h 8 0 59 0 (by decide)),⟨(jointC h 8 0 61 0 (by decide)),(jointC h 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14228414548) (leaf 15033720928))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 16912769148) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 123156577386536) (.fork (leaf 131952670539816) (leaf 136350717116456)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 47 0 (by decide)),⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138549740404776) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13087801408) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13423370312) (leaf 13826023502))) (.fork (.fork (leaf 14228676692) (leaf 15033983072)) (.fork (leaf 16107724912) (.fork (leaf 16644595832) (leaf 16913031292)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 123158724870216) (leaf 131954818023496))) (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 117661971955796))) (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 123159664394326)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 47 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236555))))) (.fork (.fork (.fork (leaf 2433163) (leaf 2629771)) (.fork (leaf 2891915) (leaf 3481739))) (.fork (.fork (leaf 3514507) (leaf 3793035)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2433043) (leaf 2482195))) (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2793491))))) (.fork (.fork (.fork (leaf 2809875) (leaf 2891795)) (.fork (leaf 3088403) (leaf 3481619))) (.fork (.fork (leaf 3579923) (leaf 3678227)) (.fork (leaf 3776531) (.fork (leaf 3940371) (leaf 4071443)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩,⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩,⟨(endpointC h 8 0 31 0 (by decide)),⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 42 0 (by decide)),(endpointC h 8 0 47 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 25 1 (by decide)),(endpointC h 8 0 31 1 (by decide))⟩,⟨(endpointC h 8 0 37 1 (by decide)),⟨(endpointC h 8 0 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 2236579) (leaf 2482339))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 4169891))) (.fork (.fork (leaf 18322096168) (leaf 18858967080)) (.fork (leaf 20335362088) (.fork (leaf 20738015272) (leaf 21543321640)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 59 1 (by decide)),(endpointC h 8 0 61 1 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩,⟨(endpointC h 19 0 22 0 (by decide)),⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690805288) (leaf 25301418024)) (.fork (leaf 25569853480) (leaf 25704071208))) (.fork (.fork (leaf 30133256232) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 34159788072) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 23690903604)))) (.fork (.fork (leaf 25301516340) (leaf 25704169524)) (.fork (leaf 30133354548) (.fork (leaf 32280838196) (leaf 33354580020)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 18859081782) (leaf 19932823606))) (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 25301532726) (leaf 28522758198))))) (.fork (.fork (.fork (leaf 30133370934) (leaf 32280854582)) (.fork (leaf 33354596406) (leaf 34159902774))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 23691001920) (leaf 25301614656)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26241138752) (leaf 30670323776)) (.fork (leaf 31072976960) (leaf 32280936512))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236611) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2891971) (leaf 3088579))) (.fork (.fork (leaf 3481795) (leaf 3580099)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776707)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 2 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 4169923) (leaf 19932971080)) (.fork (leaf 23691067464) (.fork (leaf 25301680200) (leaf 29328212040))))) (.fork (.fork (.fork (leaf 30133518408) (leaf 33354743880)) (.fork (leaf 34160050248) (leaf 18859278414))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 25301729358)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 28522954830)) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 30133616724) (leaf 32281100372))) (.fork (.fork (leaf 33354842196) (leaf 33891713108)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 61 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301794902) (leaf 30133633110)) (.fork (leaf 33354858582) (leaf 34160164950))) (.fork (.fork (leaf 18322554976) (leaf 18859425888)) (.fork (leaf 19933167712) (.fork (leaf 20335820896) (leaf 20738474080))))) (.fork (.fork (.fork (leaf 21543780448) (leaf 25301876832)) (.fork (leaf 25570312288) (leaf 28523102304))) (.fork (.fork (leaf 29328408672) (leaf 30133715040)) (.fork (leaf 30670585952) (.fork (leaf 31073239136) (leaf 33354940512)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 11 0 (by decide))⟩,⟨(endpointC h 47 0 19 0 (by decide)),⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩,⟨(endpointC h 47 0 61 0 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 31 1 (by decide))⟩,⟨(endpointC h 47 0 35 1 (by decide)),⟨(endpointC h 47 0 38 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22483435632))))) (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 25704661104))) (.fork (.fork (leaf 26107314288) (leaf 26241532016)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28791668848)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 1 1 (by decide)),(endpointC h 55 0 2 1 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 31476023408))) (.fork (.fork (leaf 32281329776) (leaf 32549765232)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18322751608))))) (.fork (.fork (.fork (leaf 18859622520) (leaf 19933364344)) (.fork (leaf 20336017528) (leaf 20738670712))) (.fork (.fork (leaf 21543977080) (leaf 25570508920)) (.fork (leaf 28523298936) (.fork (leaf 29328605304) (leaf 30133911672)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 49 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (leaf 18322784380))) (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 28523331708) (leaf 28791767164)))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 57729259741193) (.fork (leaf 41233498071043) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 44531361898505) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 46732801155093) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 29140078370853) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 34637770711055)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747749031476021552104815771662) (leaf 4292911))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 30239992635415) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (leaf 66528439902263))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 66524279136309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 35738221977645) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 44535388905541))) (.fork (.fork (leaf 47834058006599) (leaf 44535523123271)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 66527500640329) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 4243789) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 4211023) (leaf 44535523156041)))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 44535523123217) (leaf 53331750412305))) (.fork (.fork (leaf 44535388905489) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 831958574674898568059919368264) (leaf 4309329))))) (.fork (.fork (.fork (leaf 4342097) (leaf 64327672045589)) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478836625522710) (leaf 53332287348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482793059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (leaf 57731139264549))) (.fork (.fork (leaf 65427989127267) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 66527500509225) (leaf 891386950410734484999132217384))))) (.fork (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950115555052973120356392)) (.fork (leaf 4276585) (leaf 4391273))) (.fork (.fork (leaf 67627146567755) (leaf 68726792233005)) (.fork (leaf 4334095) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4391289) (leaf 69827377979499))) (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 70927023825015) (leaf 69827243728991))) (.fork (.fork (leaf 69827243532351) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841401)))))) (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 89619124215811) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 4456847)) (.fork (leaf 4571535) (.fork (leaf 88520417992721) (leaf 88520417943569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 134704470073493) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 4571541) (leaf 100615985488007))) (.fork (.fork (leaf 118209782145159) (leaf 87421711769627)) (.fork (leaf 102814874558491) (.fork (leaf 102815008776219) (leaf 120407194820635)))))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4538781) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 122606218076303)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 4456865) (leaf 4489633))) (.fork (.fork (leaf 4522401) (leaf 4538785)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 4456871))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4489643) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938543) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (leaf 134702591025301))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 105015642841143)))))) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 105015642742839) (leaf 135802505322551))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 4424121) (leaf 4522425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4555199) (.fork (leaf 4571583) (leaf 106115557171361)))))) (.fork (.fork (.fork (.fork (leaf 106115288670369) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))))) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 119310502125705))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4587977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 123709085556937))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 4473299) (leaf 121510599237781)) (.fork (leaf 134704738771141) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 122609976631495) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)))))) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 4473303)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 121510733373595) (leaf 138003542139035))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103053766861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053652125) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))))) (.fork (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 1183547452611514839356069363806)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4587999)))))) (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 123709890961569)) (.fork (leaf 141302345474209) (leaf 141302345441441))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129207986053219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 131407143526567)) (.fork (leaf 127008828350631) (.fork (leaf 1203352075904991068102371623014) (leaf 4473319)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (leaf 138004750229731))) (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4489711))) (.fork (.fork (leaf 4506095) (leaf 4588015)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4522485)))))) (.fork (.fork (.fork (.fork (leaf 4588021) (leaf 136905775538359)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 135805189939383) (leaf 136905641238745)) (.fork (leaf 136905641238713) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4588027)) (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))))) (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 1267728283084220674326203465856)) (.fork (leaf 4588033) (.fork (leaf 1089541) (leaf 1105927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1204243))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 99517546799151) (leaf 100617058443311))) (.fork (.fork (leaf 138000991215671) (leaf 138003138699351)) (.fork (leaf 11275427880) (.fork (leaf 12080734260) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 14362435670) (leaf 15033524320))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (.fork (leaf 10200743955) (leaf 11274616851)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12885426195) (leaf 1597459))) (.fork (.fork (leaf 13422362643) (leaf 13690830867)) (.fork (leaf 13825064979) (.fork (leaf 14227767315) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 16107044883)) (.fork (leaf 16643981331) (.fork (leaf 16912449555) (leaf 123155503644696)))) (.fork (.fork (leaf 136349643374616) (leaf 11275624488)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 12886237248)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14228414548) (leaf 15033720928))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 16912769148) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 123156577386536) (.fork (leaf 131952670539816) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 138549740404776) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13087801408) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13423370312) (leaf 13826023502))) (.fork (.fork (leaf 14228676692) (leaf 15033983072)) (.fork (leaf 16107724912) (.fork (leaf 16644595832) (leaf 16913031292)))))) (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 123158724870216) (leaf 131954818023496))) (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 117661971955796))) (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 123159664394326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236555))))) (.fork (.fork (.fork (leaf 2433163) (leaf 2629771)) (.fork (leaf 2891915) (leaf 3481739))) (.fork (.fork (leaf 3514507) (leaf 3793035)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099)))))) (.fork (.fork (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2433043) (leaf 2482195))) (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2793491))))) (.fork (.fork (.fork (leaf 2809875) (leaf 2891795)) (.fork (leaf 3088403) (leaf 3481619))) (.fork (.fork (leaf 3579923) (leaf 3678227)) (.fork (leaf 3776531) (.fork (leaf 3940371) (leaf 4071443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 2236579) (leaf 2482339))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (leaf 4169891))) (.fork (.fork (leaf 18322096168) (leaf 18858967080)) (.fork (leaf 20335362088) (.fork (leaf 20738015272) (leaf 21543321640)))))) (.fork (.fork (.fork (.fork (leaf 23690805288) (leaf 25301418024)) (.fork (leaf 25569853480) (leaf 25704071208))) (.fork (.fork (leaf 30133256232) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 34159788072) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 23690903604)))) (.fork (.fork (leaf 25301516340) (leaf 25704169524)) (.fork (leaf 30133354548) (.fork (leaf 32280838196) (leaf 33354580020))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 18859081782) (leaf 19932823606))) (.fork (.fork (leaf 20738129974) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 25301532726) (leaf 28522758198))))) (.fork (.fork (.fork (leaf 30133370934) (leaf 32280854582)) (.fork (leaf 33354596406) (leaf 34159902774))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (.fork (leaf 23691001920) (leaf 25301614656)))))) (.fork (.fork (.fork (.fork (leaf 26241138752) (leaf 30670323776)) (.fork (leaf 31072976960) (leaf 32280936512))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236611) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2891971) (leaf 3088579))) (.fork (.fork (leaf 3481795) (leaf 3580099)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3776707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 4169923) (leaf 19932971080)) (.fork (leaf 23691067464) (.fork (leaf 25301680200) (leaf 29328212040))))) (.fork (.fork (.fork (leaf 30133518408) (leaf 33354743880)) (.fork (leaf 34160050248) (leaf 18859278414))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 23691116622) (leaf 25301729358)))))) (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 28522954830)) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 30133616724) (leaf 32281100372))) (.fork (.fork (leaf 33354842196) (leaf 33891713108)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 21543698518)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301794902) (leaf 30133633110)) (.fork (leaf 33354858582) (leaf 34160164950))) (.fork (.fork (leaf 18322554976) (leaf 18859425888)) (.fork (leaf 19933167712) (.fork (leaf 20335820896) (leaf 20738474080))))) (.fork (.fork (.fork (leaf 21543780448) (leaf 25301876832)) (.fork (leaf 25570312288) (leaf 28523102304))) (.fork (.fork (leaf 29328408672) (leaf 30133715040)) (.fork (leaf 30670585952) (.fork (leaf 31073239136) (leaf 33354940512)))))) (.fork (.fork (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22483435632))))) (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 25704661104))) (.fork (.fork (leaf 26107314288) (leaf 26241532016)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28791668848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 31476023408))) (.fork (.fork (leaf 32281329776) (leaf 32549765232)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18322751608))))) (.fork (.fork (.fork (leaf 18859622520) (leaf 19933364344)) (.fork (leaf 20336017528) (leaf 20738670712))) (.fork (.fork (leaf 21543977080) (leaf 25570508920)) (.fork (leaf 28523298936) (.fork (leaf 29328605304) (leaf 30133911672)))))) (.fork (.fork (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (leaf 18322784380))) (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20336050300) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 23691493500) (leaf 25302106236)) (.fork (leaf 25704759420) (.fork (leaf 28523331708) (leaf 28791767164)))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,249914984625692740376979467474434691074,36348583872420101510567642270797831,249914984625695158228834904699001540617,337644439144631823594504201035474407436,26611551472501694385986224773140494,200727545010089187232405967261389066256,186104251986542214890497141950568992785,305741587804228498985678562294759821330,186104251986539797038821883895200616467,204715715923834479875035254791665913878,38944762041267400733681391961640986,180786690887057399296261342489443831836,180786690887057399296261375476134842398,4536095224758256227553485590559,36348583891762914624401709066096674,329669314529127012267222960764056244260,40161567950068951842328705229721639,334986226631124635566015799560618381352,249914984625695158228618696732784169001,24502874215652748996693369538678826,36754123136655471211105567013670957,38944762046103104174287087970193456,22068687851214777970012097658523700,281815159094122286975633414628268478520,233962301564917945434038904101108486204,204715716399240931661029344854877540414,252573765581478272060221599536183152704,186104251986542214742670987781759832130,196739373710084838569004015051107209283,4753999269073820604872522731588,180786691055414826934773596026428461125,180786691055414826935007800800579948615,22717804196366732980586532435136585,3169205089899514502266808701002,281811994949073091083036218040371122251,34400878286054996355003299541553230,334986226631124635566015735788138664015,140940972112,110339657810,2439314167801031911181859215795346656301141,297766625527204496884829708158133866582,281815159004971260743622292214492958808,337644439194149424428049649083057311835,41216362200273177183272971102195806,36348613544294680262263128614473823,337644682622678749505226878858565652578,24989711405599679413259709092335716,147387617381,111951057000,149531234409,129667010666,146314006635,139865002092,149533528173,20122051957483014270628282619662447,212692057483959033993285391561339703408,212692057414605377573633345066795798641,310722272073888647323062388,310729355623630548272943223,262366567959297537872760953,129667797115,146311647356,281811264772426257750606996552715341950,281709381577642519368962175,3723878398533872701730916634754,30506011848043778176203174583111812,2991094064391856910206391095430,3268289863133344097525284802695,28558900489821458316007685877665929,34388352219162156208267,35569088025429943980173,249914984615784383621548223609961156751,249914984615784381850534671952799076497,212692057929625910616795628322530791571,39674790119581311752153971198857365,1687921509493019135519189357513169085173912,25962752021863400093065534578921627,25962752094399687139706233443356828,1644360053834124851057981014944967000494237,24016036828635119678110564402598047,281815159004983351034998308820271501472,34401264525765547754731697400451235,186104251986539797038821883895201075364,180786690857339584946068513693184037030,329669314608361220000863092695000158375,119644556286174483091781704285918695606,82217674732442497187135584176420144292065868091580,252567355894381476621443718037472710847,12332903453238093325509526112276676,41216362200273177273388948142854343,4199373111202938668743448072392,33265310942300775141890164678824143,32778473654422589195156423413698768,31317961906845500442008207579779281,37808808416699888321852770611728594,1782712243390789063004150403284,3723878398533908730527130325207,186104251986515615127724256599308767449,12332348817410587566824342495006943,36750328120510008365280,12332665768746270851842850261405927,2545508197900856370166179139817,25151990491887668129863527463325931,28484961778804814614764,28484961778804814614765,14605048363886200681223671378972915,337644439194159098196006006725696950517,1505481382111040180887931162876,165503815071903326696741732516450898178,329669314529127012267078777397937967368,11106778464317188261900214334528162818659815701,1505441481507866366797620023577,334986226591504507318584238012697940311,745361458250733975425032598413095105485347449726931361,27720770172853540795004217640458850051796682060900101372261461503282090435,22717804197567836786166188569006561,15543196614053781587748160761702437759291502453028736491861918543725675417093250585087]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1476827697760083261729652495422503501932572003957312129452198364139342004522678643680665214382847772502781831093591114456850870797216247290665824119922739523725232286235191076248419151028003787926945644261699054611472254917815334920080055325731760693876409798239056451379197123534573045417459294155029153754138187084448108687462825802935400558039014619727259371981244404531085847767608860650419760668463854764529088981874303548801261462943135370598540936062013239387013190390004687125292968142721047302969899036883735685350829789181691593449190038489536607371446312235480071753445003451337692949430001108515436871233790092936246059392870377251375877665994469385594755378869203207982333428566991629882937640603535026961670885243766369484532764307978870866114329333554791890486518386006355338141613253295069557048642013879542422115933091273377537375903288968938646060102884871246549516154932716794112391233382080175832736399901318928113804476108987625824518890798869270198546519682475515384332311698719673729655038000837990089668882880120504086153155364582670432524782085698108434115634457959270455997254803983845620152564204879373588075934637119057767434667387730445756132568443515547903767880551021024547669191102853183022448353365085968499450826903192287088003076923913631406159463176781595018063265494355058100975123440477310473985216028436477117066726457041276985908011617670349049080841656771445223216152147582062754646288851539445309036074686311708309829211857796685009973869889903725910694085088677993161154637316398013911103669074133857828097093717299374236341367804341930586476007985473328677660702235891845540867003488647923111170442724327782923710972889729901224268407397930840267522209522315323118648198069508333561952567739143774466773794578712582405824059538687583337812457223341740766509319990235282521291733805473968411990010461052351175373472904470708658580380252490333220736127740107217589906231772987150068836286784896267413012307399193816398535191983561428738621194429679228652939242038173845022107214246309599288323525243564389268014606109943969964420129660069313953375886953459036927277899708264430917848613301667401929531232405088511186338618670223759724906820644669089952657736775316208912944507319467651792924128423430442223168938459492833508397585037446255168611598668787429732755505359351824497778376447122959103496204883404516940364513939163410568272604386189996788931731860620158672942987820320961636750169268077230187537378796609223975450928966733511955293917556800757613548306399980023892376480956813771975725688771500361215230403410702760687228042748102406922470964920856928396369134525936751086413468465953691331275786794756164359956660061906011284187065465058147331245094149813415593604299968566166430769274923035748274749850690940538165850263472181920541793711900185414351579371226010343572945487892718855573872292640363245194427911010367273362203930716755650659344207723807352767835233275080189257667343481025053262872172130506504653518320585292043113530182864835119373396003600793810565300189915291993604121361006271707257064193551819352139815590998130025783790288055509982640837964304969936118262335471050874823827133308547446952513281853563384847026452262733774142910563562599449124886041708826871882310617126)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297767842154862020708585894520412967555,50423787118732048436506592714461577389465062768247463208915698,413071664076652940791862007516871919252565476218087270437429023575,20203112337738224212161092577760100,22717804197572706780649241734026086,1505441482835941850517021496170,225985959678009861941595997354538439534,88431287059663199561875595973254363853903456998258,40242836246231324739646833957540723,148459852660,50421923541288958533628185500027970815190659908334690154681205,25962682735907564155164629111149431,17200444091763938610147833189340028,4437082994599965164110731023229,1505441477966001415057699869568,36348465030176330186136438178845570,79660492936459243168279190775188774686678399423364,38944762046103104066176506045404042,20771604159087422911487507434148747,337644439194159096572332202881644893068,413056397650239148307482095616228163362380911426911314817308529549,25962752089563983807211123655054223,7405832655303098032860190200639126858159774909499028280209,4536095224758220198756466627474,4952060006904763897976056320915,22068687848796335998934887491474325,42594189297145527381072347183256472,35374632025900666463176820036080538,2504646385162247045344412018594736892187549,4001278522268382470111868064670,249914984625687903935524994637622907808,329669314529129430118844100839923422114,45191130075743243011988127459414947,329669314529127012267078770800868201380,44542568424457712653901311507501990,38944613459447729001544549563110313,329669314529127007691781828566540882858,212692057454248473050364196373801210796,41945152189828673927506035142103983,334986226591504507170974256626002564016,416363076617914997764791393537212502624982666956253239169484690353,4555904682500627811459051951026,30830976061325863755319075577107381,30830976061325863755319076650914744,37321971173552990790660860997407673,2693952182760441666778899551164,1137509385371621685994188157317080332076561649256305598,30506011848044368562085525836174271,4199313873395037688543783949250,44542092968426389558421815418262468,37240425511111788205800804955296709,37322020676646714446683558369596359,305741587804222453912633502745214981065,8921354423558972639495860784577564624485454796,28558900526089675608296528441283536,2373977959347879584934389398718513078211539,26611551472501694331934218119287764,3941850149484205748954369037269,4476666848432088471460024292310,148460835799,249905249059177049409469909313231000537,84044997826681856538151039407935639937595235472349,5031294213457524220588436394974,3486193907448872446047302980575,30506011845625926320801133582652385,110356576607101797108096338200095887757124739273700,24015571422417713554258430401975271,43649904659370430398951157337265128,1481004570367263352856031381048371540399081,33833218411203021913760687714833387,46824574899580458432181784957446960892412802834562319823621493549668340718,30506011848043777960030392468935664,38944454997077333451023074685096945,180786690887057403723516010550748517362,289791419692923541869961864077247124468,44217812128272677170821680373273590,281815158995077412869076046160164295671,4199373112531194322840518398970,43974185499524142786551292382254075,43649666945865716059768136361677820,45272259714157849693683916464559101,44623222606840996240117604423406590,44461201043516497215909047388705791]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 328862027881748963198244152127043944515272388557765349744241932973832300449621523939787669403303576252487286750594162858403558473549636107370755161897538387276107315245448443580816941052683883494740848908938200450353733881253823400781606366397600004459063338695205301922061352500348717631061015339815551191087273015339946477622564559187632842422054445030821383159532017904312318106520361547424203450978243858629802373097778500333628558271454748626012404046614723098744164443231566772756104083010985154259988409150673372073744455221392214007995373386739806040159936078515189392528914808197840968894359943582835577047424384224694894563550958634785556071836659320452014987461294999949083686286020356500614811482844194733177092463789754308034878593719766690297587664029073612150907907178452797027017031807453273805259415821798082282001217093561061589534163952930100357462734571155125673484669921207979529621810724503182331836725014634979239104242608032423687265422268427440896767678861120732525307720751574605601405000184874801504407809625114970620360073988147144056915179227455576943611373847973671443148978314363619475145092072000620548977800930470202399703018892014463100130044860683330358300582450008319648123273976634830878692057062158581908656436596903434886350682468185218324951705074125421536876558475466136487798428069013208858918552140731855620994640304633376283321777156693921663522855271072444281762667999761367486047579256559846553218077695095227762764935946937329724851359599943551132850818889537016953993165770569210121904660914313429360405734519450381530637518527686134697911887691664674096420762032218974952185181624140836879371752988111019651194152229009777296025778980796129684454204884864405403258179251002443637296375660907913782293350545738679380873347039422858405221384251286831647697892791261589474930253272688360281924138554030328577334008598987451441830890270510521043500653326447713489444394779371872435331601808404458982371445922258687462998637017190374496498672116311390556937170024749801326294364877492507687500042164437132065785065846552271394247432978116661557237939797870039819660510645301392857230641299673514813473155635953550721473168616087495488355049678723423572538525140340738695105023391081796562004649282355950292515787679423732642416937834610056852800704536930893630948903871367874660118670185814715184906219658896346282021752391506296196463728180628683623652556976578544759596473364767014269708745264662605471909264704174286509280490222527924038787733060239710849562198465308213256610755231400319916675865242885590574776988683503390463651248075840810849089791878410785061652875371366040387514894003151167847140525456371464868435721624612550894327715175557062113762021462244084896544589451731235836440292271842880341582006627328126317638245191931663107608641438733085782738196357178188810941683012617207031398467266719245786457249345291626013206746650794748698914663234356297737365128614977734212708433141502009152522023661201416292557841944015373955070306877430553242638154128500368196645379655687879982732899846120937042941773316836046460645493774886118438233047413976254171632490595734045125115470110344388446767881628089467741470953852155722608537080713369112961971750209049042417527038330015606)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [44785719597174923942692203409282048,44461359499843887198057040104985603,45110475893359959425771834543510533,45434994447018386152554990564086790,138791326727,138791982088,138792113161,138793686026,139867362315,139865789452,145238234125,145238627342,145238758415,145239282704,145239806993,43893055861109536104855503377110034,43893293574614250444038524352697363,146312369173,44217574414767962831638659397686294,140937827351,140938351640,140940448793,142011307034,142012093467,142013404188,143087146013,143085048862,144159577119,144160363552,147385390113,147386504226,147384996899,147386045476,147385914405,147387487270,147384341543,147386373160,147387094058,148457952299,148461098028,148459656237,148459918382,148461032495,44866611522084816285204971438838832,44867086978116139380684467528078385,149531694130,149534315571,149532218420,149533398070,45191367789247957351171148435002423,150607008824,150606615609,150605435962,150606222395,150605960252,150605370430,150605567039,150606943296,45515648629401669738771283479991361,45515886342906384077954304455578690,159523262527675440884594720916302337091,45515688248320401180953658309940292,159523424806761728873311335728447427653,131609150117448007902241212715644425286,43812342201985809133755960339600456,45110416416619516040888584421905481,44217990394058842542234905365320779,159526507950930367488157768059916391500,167501875925639862725580610421598852173,162185288936490540856786329507153974350,44542608043374968266413220667003983,413071664370984889262625886889453060059002582538149458322512778320,1505413674000315851896185263185,34401264526974030852492955592594514,25963197756440607443559670334100563,37159692081219635016118158491751508,309729758638744421663963269552419738709,5031294213900534324130001359958,30830976061325863755319075576124503,2931508511770125558515583161432,37159692081219339868212979138925657,4555910727129671834804542805082,32291636424574613711617968346076251,3169281252668908119266956416092,3169281252668872081673844429917,4437086614293784211702045217886,4437010451524426632295009490015,4437086614293820249297304687712,3486193907448908483642562450529,3723878398533908730527935632482,3723878398533872701730916668515,3723878398533908756916214699108,5070913132336810622118589895781,5070913132336882697304813868134,3723869935610413541557664486503,3723878398533908756920510714985,3486193907448908474844321944683,4417277155518394959670354580589,4753961791930654664802058638446,4753999269073784576075503768687,3327718239459457803828834079856,4516285764802221305012859180145,4516285765982939033117443495026,4516285765982939033116906624115,3941811461496542637806823085172,4991683760158784831759117456502,4357848779192263241168394654839,2931567749578026538715247285368,2931509719957967308410813944953,3248480404358026903089242707066,3248480404358026903088705836155,5031297842006212819711761978493,4991683760158820886948710454398,4991683760158820886944415487103,4991683760158820886948711502976,4516285765982812925730270483585,4516285765982939033117445461122,4575694797429831507103957062787,4575714142308998702820923479172,4516266421989107470946063881349,3565402728330794740662689600646,3288099321908733349558586053767,4555904681762703998716461061257,4555904683533645479585176229002,3565412400770423369019350586507,4753999269073820613670764811404,4753999269073820613670763238541,4575714142308998702819847902351,4753999269073820613668615754896,4199315081582879438439014732945,4199373110022220940639400629394,4199373111202938668743985861779,4120135278462438790265752261780,4120135273887592216790255015061,4714346501600092891192249685142,4734189810298395324043813131415,4734189810446059357424277460120,3565412400770423373417397097625,4833217762395335503453114078362,4833217761362263787724288038043,4120135278462438794663798772892,4437086614293820240499064181917,4437086614293820249297305212062,4437086614293820249295157204127,3169281252668908119269104424096,4555904683533591429792578016418,4555904683533645479586786841763,3248480404357900795702069695656,34400878289681773813847194585011371,24014927634359034497631122274653356,3486193907448908468247252178093,36348613544294680262278551577203886,305742966938750860027394045238614332591,25962722379003041012127721604519088,4555904684271605314527447880881,4199373111055364716153771660466,37321971167507623768632019378082995,41216391921713714539212265485669556,34401264525766285732600836907078837,4753981135186490356633856152758,30506011848043778176238358955201719,28558900489821458225922484426282168,30506001937269170889557269914817723,30506011840789484866328297576567997,40891873363220765035519318435796158,30506011848043777960030392737830081,35374939035030261663501614721930437,30506011848043778176203183173145800,38944771949623418457329287430149322,3486306342124979222029353882827,30506011845625926320801142173078732,5715906952547434468877138165750547525143713307241195075522993219802321,24015403025096113002293316307948757,305074134011438337128841744292856304855,359572481838628352907392330193072395485,108679582387246384565439311781967595399858722047480149096109281,30506011840787713996911619969029346,37321812696675042520708286523020518,36997244631460116396829827500610791,37321812696675042628810070742701289,11770942771933746296432997688884831961569813430539111535854,372203474579307724337596985681841820912,38944762012251852933385782236812530,253903155390880393487528392234463106291,212690516020836410021178806148493481205,212690516020761455292052988652118086902,41216362199064251453774318968149239,36348613544293942248382821322200313,26611719851690145441419647567271162,30506011848043777960030392469329148,36348613544294975356125141701793022,5516526806482755459275999810815,364889393821759551409513062005471810816,364228999129663235844817212244012668162,36348613544293942338457013966607620,13470597561009150779875443102776468853170017541,372864761796469046646935904367153878279,416363076421755568533957488977645265887514107243790423416812180746,28558900526093217473239471461766412,312388539039925561306543380753816425741,38944762046103104012139907586725134,25962752094399687139712835882325263,10125621908139062083067630774861919879709693202,10259399148764875065692265552726518547069113619,25962752021863695313050305719440660,41216362206317068501699146976498965,4516285765982921018718397142298,41216391921715633288841700593538332,37322139533397595678552304642299166,37159860451945310204367207345001760,366885183194205914126007423695959201058,10259508055075054223774977960131115539600348452,38944732330706457938591391767598374,372204042546194121397460360335843202344,28558900526093807769038834514269483,37322139518890485843187749662102829,697740538412041342737865508043368125121372188856537338421071942960,34401264547527393225536329593558321,5031294214637899650934769095987,92449970498403261689264237275154865040507854755129,11329965592705742302116361449866802615814821179,4991683760158820886940388955454,4753999269073820613668611593535,37321971167507623768772758745552192,168821191800840131848027118312841203506587338118467,32778473660467661069167947305030980,303081509101040877041981006692003091781,30506011845625926573037906215736648,38944762046103104048166506657518922,4437086614293784211702042039627,36348613544294680244259755021210956,5467043063247482092334091998541,4555925234239507208155616023887,4516285765835455165716335203665,163707095806940261822744491173639092439244040738132,41216391921713714629284258033079637,41216391921714895220887385137386839,212690516020836418285482280756957943128,36348613544294532688325962169226586,329669314529129426429441249515931178332,108163253709872121097190618865302575331717933471070,2931567749430542671314674816351,2931530272730134617810258924898,337644682622688423272516633379289797988,180786690877146625427060645501893612901,180786690877146625427060665297129739622,3308045405389407639757883118952,40242836246231619401088478442165610,36348613611995263976402144514282860,22068687851214777970012093631698285,40891873363216485354801648857945454,329669314529122175530854708355058374000,38944762012251852897356984680977777,27927636695058674518328282908005013268621797345091675579151898834025952347493285598585,40891873363220765053538114991789434,5031294213900534264751002129787,7405832655303098032860191580090586048660726147649689097596,40891873363220617479517355325953406,253903155380974455616898176337311634815,30830520495764334128664042811561344,30831689113579566440878774853440897,40891843652659379770786331343197570,329669071219445975590504187168913102212,329669314647975300667699457731209991557,329669071219445975590522201567422584198,27098557110553226165562958680626567,92816148832583733570785122053960283383422613132680,3723877189607836898926196954505,38944762012252443247225932884710794,3248480404358008888690196354444,319035490404372015524014714357975717261,652583508372738039732870895018889753183289364921816463,156864157617870762744337563727712851344,85507971509219776392542182685097958881253405595025,2337505251030925999026462627220,3054519426182400787348346178359408170997141,86177518998,289791500535351403848500148974770361752,3486192698523052831418128274842,28558890586300848794961913619977627,289791500574969112473386972039515608476,159517745345789463602844991597086512542,289791500535351403996074101564446774688,180791640716103037802978328794078909858,615378959296248039395661221,249905249059174629048298761330619094441,337644682622696886934710375181049501098,25962128096455789640779783964759468,36347989618887069809970807240136110,40891873368057206489989958640244146,329669314647975300667573350337057658291,186104251956814728543199351196382139830,36348583901434321181318742463747512,30506001942105612253966901412795833,13462710013611808217151497037671869543427146709141792855483,204715715923878005484186006542571312572,212686865177196978851373818865549481407,200727545634048443732645679314963469761,7400923369115981050262534844500032091759692650620798788935593358890439,40891873363221060201438898713957832,36997502145959059028320866741261769,25962752096817538850997489246410187,329668097554835392536229035534836045261,30506011845625926573000522282571215,30506011845625926572996116450416081,34401264537855839094671104567023059,26611551471292030570492455897830869,180786690857339584946068513695331816918,24015571384941013092152927922165208,35374384433056663080426609337603546,5877887139399834095167569058277640282284994991622369881217373697218012,10794834846150292915268020629002363708123715037,30506011845625926320801133582128607,24014917728420868575359661779752416,4199335634355046747838459712994,22717804237470210811408946257204708,22717804197571378741176723944248805,36348613544293647100473243922863591,281815159054502161532197105640876185064,3723877189608053087101741962730,24016086405474498940258565040117228,22433420661205794133485,372203474579310141894088338353777874415,2700651024622628291533423876722973665039856,77468240349793795035906864519609954055926531593714,22717804197572706726601647890634227,1377018814961397307350238384927253429764400767595288053,4437078158896686718790319642104,2700651024622568841397317967286723029669369,24016086481643909323871688017057274,186104252313358385261837534522327176700,37322139546697403061859105378801150,50825570876210326875584886906397772885015163225004994116294143]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8050078766466883211182513398693157956632602290229281750534623018159792904111177357896957629219019437167669300261551416252769456175965485008727190993928099622148020469777136189062837263253998281614279199966845176769877874939925522071780838047340676904062439777048745716957287638170804314361538718554664753420275030832379805382573157734206422690123549469788932807004210698564458932532345982953352159504128129048434191369630348895168355292791097407514905072788512763769961092005809254388453581346908820868721102662919370646251236517513994760810134111032446338715355579510319244530882237668395013951363865356421409056635488068397316914573761840319711230480959607824933060634500365466044771790756884304273811927753021362577547479180234022891927091022857409722214312108162900589819259252791531585892341428965521156176333541665493580749079418949946665123678046330712993495298289970076265597359411040102757272466307717713842721071828357296285089631402908604250591394981322512849951111684421919309688452074187165480181818579227677379597274083563570839602206095957597115892431950516857009342333449054528248792347648645185810437623460529547537240952223521205711250777312305489323347203521402441556504391088206253828205372834875935655176860463100169632722497007100226111424633546214753055000304767229409684683023699779587942379194620707401372198681237287039899228643682457348966679085946674137340691848355735190781118377467379036756975911165787515360091747688623013360650884041755537775943106650260466874006911867857316561332539305847992266859037082843052350293741032238566681365647502000911355725514967981160502459739177098593434728621473607535034833316763388708939481176801869850103545841946577826291869987807845941398240440499289880531889348771670494770063295219575213097246873156393417983632105580625824702683392017195106496262301429018262580740917404661627745951861468104587581185519714357453710432352340927723468590568678886956035688088097993059778889557985002989565547828772168092432964379686719826248781221574539304647242691580256509167659798315112697498327080500574524597019098622717769420955696331394200876049947554441024728075502631633656820008301756909554385629069037998535543507420488114375277434213239014847150460870166850540817166999802819616593990339236738153199207997751103767222714362889739795041474413915830597937844389342797233300144503137743377589418062518202168204723923454374426593387581915747876263772809825818477098092356338581371501711747613598356113425859413147160729722051570382274909907694848498719157045672433290748006577915911675983683769263666357934623564914205126699326118941187663659608434229720493020472658465757529075118825810526320063778351072431051928496425462530415003668389090272211406065035042127234750931961361650676780001943961198782538572968088366891191859207823655712344589665903312126247087966862752511138985038215748992668526941313539667309644918993649580714008273643861316002048196018165472618861787838259992934935127612218188665370357866739599690371240508608312793588379496200986444214335003186570960310343858948735190732233297273470106497611703382140149673895950419767378530578342721245553567417592367608892196950150135429637755256803086060952361377849295374932549010735436680808675862058563664059497771436180581534871106160373842212819206016820707143846384259111110310391283378600773263464072755412909204372832858465262033564215072265321847501276777701056494726944001610618637827701195906206255272883476288362230553012385294691828575046775259266364855195956627203250064458912574264348055389902803593538173963821401983221360538144596947892791710628311237467434332458546448745865577970677166716019442910158693062421766616584478294868371047612764702002464726514919007519831517888731856800923767600385348597347120083688161178214225245611157597786511738960019357244919392592397581585286401586963183593728020034443196550278789759616696601206866909442051167338969299423155242677831895864476262457824342918761351753398176680462193533860874934311824488652364509931805930194666175828165902566140229888358139897878150359322163925827852479715789373068386728888949255432826728571577719539856885862693928745494143060149133681773223746852375246908275570001181823563293643627862839944970127034314556660407190473586966703651067874451111559430781235680460275150444759419197084458129354408766)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [22717804197572707068875219571086853,24015571422416532836517127920326152,3723878398533908730527935534603,30506011848043778176200975827375628,206045106139284562441307294615890335252,25962752089563983933305310782461461,30505942512518736502702754286442010,22717804197571231167219736221324829,26611551472501694331934220267066912,22717804197567836786166188569007649,37808808427581106160151766300726821,289786957275600183955413381805773592105,24989711416483701102559725712348715,27098557110553226165562959485933101,36348613611995264102518327780742702,24015403004542750683297541253535280,1524566032273753859441949344028638220686901,22717804197571378561028340803212856,4437086614293820233901189404217,24014897915335315691232747059418686,24014917721167018437698118224188992,25962752096817538760938691644266050,3049095516376232303599166139747339716335176,364226159017851685929270266100464588362,6204293319849893417429793817512894948761965077322581775954,4199393661761154389335370634836,413071665327232167535409342580747542008919597487734576536235382357,1393964077189935845054017558618799544211034,93547211872572327642957256259786971417372275611231,162184233775764140360870569237741704805,25962752021862366931282220647487079,24015403000915973224453653729416808,40891873363220765539929073771058793,22717804193947110417871014550148715,4437082995780556760637812774509,196739779833645886687998519554443843183,2931567749135250637747737106032,186104252313359598467265745455904560755,36347989616469661018706706166716024,30506011848043777960030392468412025,22068687851210498055109441380161149,3723877190198438969444136556158,30506011845625926320768148233295487,30506001937269170889537466087020160,30506011840789485172573072236779137,196739779348363719586352536799605429890,38944762012252443193167342312887939,2931588303825807262225699214982,40242836246231619959596413208761992,233954513109758058639134019448673932938,36348613544294975410161736666748558,3724005335744968292979558848143,180786690877146625427060645504041391760,28558890615315806281448172446291601,28558900526089675536219128696706706,3724019843740301400874963179155,10691898205311128026979227215259562333936097778129074493078,10691898216637765716295054302722819947180240074889847477912,329669314529122176121204561909292471961,40891873363218994328232227413595807,3486192702655213573723934168736,204715716191277889673106604438822950561,28558900526093217473210867515954850,110356576607101797107620951090827787542748952008360,34400957517844730800042557158233769,3169277634155644630609611986608,40242836246230291289558373325346481,196734181581587359190634474882099353267,329669314529127012267511116365095769781,329669071140206931710737561194981758653,40242806545342525758679089252144836,40242766921589419978316412020594374,11062503686205093260427672151650747025093367495,289792231296310772607553017854593472200,26611551471292030678585444024489673,3169280052597579674625787074257,40242806545342525866765486751487699,212690516010925636151978058582066206420,3723874771756197643273661880023,29208918073457376189238369511020249,34401264547527393171484336630306522,30506011848043777960030401059362523,25962128094038380849515685307487964,40567305290751988882081101416896221,204715716399240931513455381269547980511,908369943863015343539271958788275225623769303865265137190336829157,30506001937267399876005604162311910,180786691055414826935007816193742739175,30506011848043777960023795399169771,2814900154965600207172963535608499517069036,1005799587227802531683960924766967008064160680210863857,1436889230426796463632891239348912034877925350083237622,186104251956814728838563429156238137084,133427140352,37321971152999628327417926403069697,367551906770712188408509281501363377922,4536115777825355249546074101507,37159692092101738334143883918808837,19148456740462739592814643741038342,36672854840491326993900825301063431,4199325962653197797241613719305,4199373111055454801342875604746,4437086614293694133112160032523,25963197755239945819331059543709452,4437010451524300507314308257549,4437086614293658086721343985422,3169281252668745956693143197455,4437082994599965161911707768592,22717804197571378741172325897738001,22717804197571378561028340802918162,22717804158882210558498054978410259,22717804196366732980586530824525588,3723877189608053087104158897941,36348613544293942230364024766207768,5556114288125048972284382123801,5437330083419795930958645106458,4991680133381109777699910096668,10437984803371554735417746909729934941390214941,34401264537855839076652308011030302,2693952182761000181303219722017,40242766921589124632237455900677922,3723877189607836898917606004515,3723877190198438934259764467492,3723877190198438927662693783333,24015571384941455814010702051972903,24015403025097441167866622859056936,16065570082696290027129054286583593,19798008903380192975681924988671786,19473074317231656356605387662169899,19473054507772880967357754018109228,10259578839124853719101545651851771107510687533,10259578825830626402348473134475019734632470318,30506011848043777959997407119578927,35374988619123491063346348387079985,1742442458415038590910637794005344580048691,19983776343620637429534239202425680615553013556,79661072799406498990828966677110565560937590921014,14274088619335996136739946431877354068587583289,1676260544721728072397509576487847205041532556463740730,201698645310836109598556115135171973215076668249915,13266550584380662178397688712712924400904820987909940811580,1643327064997196478836894500729042973174178612033197885,110356576607101798487359603907814437536325272082238,13731926382360396385415947527518626607452636124319827105603,62721344070318981486406,26773830569670458164952863059580744,44461359499843887198057044671305545,150883524122283533243702548859871401802,3169280052007283877461758482251,4199335635830786269336103491404,10125594672256211347094341081024692541559773005,3723877189608053071708310247246,10794834846150292915268020629002363706244437839,85173405567876140470930848149825240306337795704471126102611793,2047372673828326108799360798565742073091922,4753999269073820613670762747733,305741587804222443877532664640368645974,37159692092102476203906832300873559,2945621759474235434965819964046242109560664,2373971973440353332822661843203198518171482,36348613582981044467807019990554459,108679582387248942639363106292808206479808244286160801813337958,22433420661209552230249,24015878431547456274514607858030442,37340191655671083145067,41216362199064251453774320310327151,101209905008,696981374021534851088436015905430244169586,102823139187,36348465030176330114072247071151988,329669314529127011234061102679575762806,25962752021863399894898354881599351,122778269925268863730902738883275895556554373732218,4753995644657599039016400852859,35569376273392911095676,3179184781248341409571515668351,31436873228929464899458,5709671415984413500140647096613392092544669571,25532906195880575080324,82955769733,319035490642062546810317863971134740358,319035490681676629395759824617163298695,30846685513757909161864,33207904797183890265993,35569088038618712872842,33208120996354283116427,33208120860014841272204,37340263730857307117453,33208120983160143583118,33207904660844448421775,35569592367010187679632,37340479798086304634769,35569088025424573339539,33207904783989750732692,30846577304221549959061,305740289611158321551894995627609266070,37321971167507623606509014558021527,32322425044052719802264,34683824458269656192921,37159692092101738279995128829876122,34683608285487542409115,4714346501600092891179362195356,25532834120694351107997,25533122368662688864158,37321971167506738162793476499543967,37321971167507623714595405614913440,34979260527854463063969,29665913599521821661090,33798056470364287506339,337644439194159096572025925095593187236,2504646385162247040504576525152799785850789,319035490681676628510045789747369580454,37321971173552990664417101361026983,37322020676645828426381897639761832,37321971159045142977293001391970217,1436882662589568637706964822320335444765721230605653930,305740289611151066963959639724826138539,37322139518889452248935698279274412,305742967057593102470120502571918006189,319035490681676628362580013708703537070,38944732330706457668276424519817135,305742966938750859436593759129984145328,337644682622688421649203181259380594609,41216362206313673724240839773362098,36997412993724048717539388296894387,11285380432537194792749423386975133786685675444,366885183194182940403309992635133433781,329669314529129421410845856792834578358,2700651024622568861944482072042191928793015,2700651024622628261305703017232061942044600,416154216156284131382827206075266156686966501674679544555044200440937228900281,2700641055169211530817395577650772617828282,19148843016443869053687161038673851,303083537579696611559932339797715687356,1481023850501630978185743650274614725318589,305742966998171982207735727863200585662,92410168387665774227149247423595519965054092994201042496886719,2504641069548526305335371426180904616826816,305741506674584039601748245860300986305,37321971167507476032556424881608642,2700651024622568840183817318978866784081859,22123733193708570964241803674649159920400308164,329669314529091945006090111626037008325,1377018815095212671564847581151159802217731781495986118,305741993452420570985492789197263181767,305741587804222453322986210718084863944,303084186616814806974820963500683794377,175756099038706969950359742076466681280298733901770,2177967334548028111962961260883252571903947,41216362200270815513598770016786380,319034273459790959834652666715211143117,38944692706953794195363376463976398,36997412994931203487450418257696719,319035490681695972651595413098894825424,303082807343622610384487175466412251090,28558900523675365833977211120031702,276497598014420332608055647049714866135,34401264526974473574346326309705689,329669071140206931710737556789419055066,4516285765540217175348414257116,253903155390880393487528392232583796701,212690516010925636151815924593944467422,33752148201164298551842643976755168,717515520338587668906927377198853915063324094692877830873753884646,116933333969616434252208668891460359412122296522727,23728934877907250036687133182407866278515841001,7847263242607742227210763747446380634049648053007063193582,36997412991305459208547197675345903,904032306555553959089378854978226219589029092858796016,329668097535028352202810854116779628530,101033011130051673052832221885610104820,2700651024622568802706673684664435073456118,2700651024622568832929819175030164441110519,40242806535668758018520627474339833,4516285765835365080527230212091,303082807244581361578370069700687796220,28558900526089675536219130575755262,297766625527204496884775658367954720767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 106562588792890420851292912063734687107735268884859100001957892446347069559202751274605521479560251061568820683991995710402209335498172762694950092964530428109422748407506222884859881893642889615891743628594690976759849191878448896063963971159014118968233418351013947279853630247890842040022246523771212855175394583151208242343259624640852653739108309029504519095864796285853274040000728834745040824715311579602609906453494074878898054731281393659663784111918666262964919436422330098872176603174852816128514412901576659281794576441792844268630455870334311886315995914648690393404728104562523891661394822816810212173911862960338651394284966913252947676256622151273673371969986598352494387921056209214623875422141701324164301552857308252042163689578051729062267693433302152704886456693452524101017712157998665188696812064495281710684044957879640465296144133202099519024344798710678810333542054216944486703382820716509574312533199077538111214744184337510365497073217640165540519415146537166426163698879771516400131259027612015914603199156983880820586256225733318288184161634082628638676955918348097278684839949016296936206884971933658109508494287686552839997547987144488014395740814493339180789079719712821414389250919893876403906823848033954512927570468643599743500610833273240734345387499418410205607160873563852691813069086209408255837998967069736231147089662421184813634146508506090075806749702224574254317703766633923058972391279907305023056054553447680255292722595615551955993868751294508844364049048614726906540472881155211146318154700830297191088175743258835248869026923220120478172788948977592730154629294133207820370816923884946699689066887658012615822197904568001432021379360559544443036495251600175021126174285523580301150799799998944373123313124677030923253740720534008232837009794093111872626975031776403180293139850627911388740076223302745433297102878086191227308498953846489642660117314733164561996106001442170059391372871322350268181352234576888125105446196687668086889039047131850461839472136336163793213695947806505667730219294842860450114723976865870950982535319746981467903467047272691019262339551128878245030506530529423299560070464715478684668404651361387362004162121491505325233803295441747438227717378836572942250748688451269793181246236007582111671001539240148086500662942647441544668594930127496454977381746023683362075929537538435255756952188058730228509886321565751996885096014566201636475213246931487224686822605300208568467929704071907002148236042660264843602464825112649932522557459383297925001870919986779024423060038181124069790136102948001560922151654944051470006115423123656084620014882370619092238734701979202337346856089018142336665063662444891240322573355018384859078771045079887230521340638472054024675567961343550899937028525921086779624581022418882906789348221924138526725673182113106004326694643108503991753459766242103571034032993466525017583804072694278977131259581485672992694929864169418012874823963663241038344494852680671573077498914565193758603076089402063496899851543334852450599431714139759927923945384439669760360261518869631171193126003692046168679687123751212692512620122320324475720143611765602345673124831132065114017072725326074818278348880234473469295377668426381062716974308697799828771953509228365887648254626264496994068107968099127621124617085814303731580933029800194327138616151476369693487971399696051165802516319609027995897740923890899357317542944427539511047088679905948152124575436950066176036752063219418022646771471739827252593279666344554343456806453675025897200889945297304331121278522373706498289055006624568585469439169584442043967344210516884870614402936328205991299457963958096297177249867210726199513679507250197295733991561394692221022902155885989687931934456190959795257110892501955249849670643408828110197634836683447207523653016123549077546793131958046007306524031883617421312225676376762028045264902347831329778620623049306391511598424557517034057805015223448891646803470432096439394702625275000502778212078715960400888669717858990208694908132095705665192475987150697136560661083104188039444441085439618994230521483554104382698419211004679408045121575234914182821336399035919367613343688261926018166259797568488877386624584929654)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36348465030176330060011458282919936,30506011848043777960028193713592321,36997413005813306805456352475453442,329669071140206931710863664183571388419,9817409272856838612226288759904260,297766625527204496146905902017716164613,63215655496866571367130965926639344966181195094023,33752148195119669453769498103224328,30506001937269170889537469845116937,2700651024622568841392743138593495958788107,2177940749988112413645503184742046965012493,2700651024622608484491909344371330362480654,25962742190879372856670636689332239,329668746621656897552262067939249231889,4991683760158784831759117424659,110286814676648687275628708295302249854971149843438548144494612,25962742118342052648240021454493718,116933333969617100732574493059120497116948065425431,41216362206315444395499133776533529,3169280052597579674625787303963,85080733578832968616918314913085560861,359572319579343057671498748664979494942,108680367075860835000281059097808230744737917873310405797451808,18418339508705483100053110328530979,11062487347334487942603347811156493484757686308,757360023860510168089579859809052980194415648904419365,329668746621658110020433045056185178150,35569520287437729044520,73348596419514594498602,291385510536963451721619500,44461359549416339686764894381774893,17850580627670784019371763130013742,2337482280554747354984036800559,2337496788550026446072191752240,2337496787664582730534133274673,2337496788550134532463248644146,168164624139949414139414454985749534771,2337502833917084354158994757684,2387005926754846318955273492533,2337488326069397230059025700918,19148773691793109657040775889393719,175400535984487510605502791084166538251583221241912,17850580620416196084015860346886201,2505848170378668872755913005114,20528027062451702244878707438753851,20527908220208668718135265504892988,20527967641331439860103998721333310,11230842773833383486427113978670320027420851690454467057727,162849010419214244934315483090580510784,19067644053388833872621995821733953,2337496788402452493482515339330,19554421889920217617165332783929412,19148773691802555110586853605611589,201705781375031860890045396982390915212156326221895,914774713109143552295425461189450590853196,421299188653405356102680122682033643697288396060444947494830970977,11419293808045283583697273378898946785752488035,20161115160430789889337098676050276585071810660,319035490404370806155329124538576902259,421296576937757648567987743767737654105529208330125226651215829118,1219686994897088184107344830799966133033133,13462171238340134492622881656990468549127444458930342303919,88431287059663199562053905286800548102070016776423,75275095923880524346914554723380932221189692332295,196739779833645886687998519554444138827,4697654124423433871282082088557007066106377710629967751466418001243388529878920648037987573193073471114025360,85141391652732711925225296317153869289717880101265,421300192867089358820026939442735044227398416965033676640900192662,3451291179967637419100350554684566004725150501649156795913636483275164,92815390520116748962412667223870686440741725149601,1121682348206450054021066522562751887874467,38944762012252443229207136328718756,127328895061090253858137709206119827766741969944754776115401373162609347712908756003625408,1043082288747854141163664777810808085844969459216928672336738080889657675754476589653938510286,216231605690814309601596250018211880809178255917504029328038730896306510338515,4922313169478949761892550810071,15543137321269958062410979288956387088356436934908803036644737436267510291321957489118,1882543290639373294445270649810947569240499862861083560767799107976795360030464489,19148773691795766096273781121718763,11539956788151975915877877798950863032569219669132343020863052183070451760492435509298646487370130736183611893183758182839671571750689279]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 102308831877863865344546050453886244478123078718184363505356867339454067068451048666459800563746027587802299027162539314903410782905367291458423292027457159671803239464879484257196316113503429597247252556020232057824653416062486607843569116042003010355703166589144698641101075372182382819322665642993549194668606877736554303653197182294425378552070193494351472249105568378821628781904513067277735959381714749122900268051509034342106757050755926226665772883446925559903610367086297407232263352026050208689131334381242104527317128034116140595349758873432197545920302245513574099076168192377370285467042274051726243322210149615671945420464063180990512826391939708905268739520991696307834667793840437721589928044962552713039158417024760825506035654362896845850025967702755582906918668401902324496637653421922883520665894551756488403841550841528833996835730978949698547659911264511042143325318131044631106032822990428441909343952646433625444811234512941150008138764942474788262703195916388096042958622928916029551775909289706274615298200919473789518862300770486040026168485707549639980248395566563778454808156355411652204709231672554972216094299659203997007078065754410750187980195096184186874757660322045253805340795478128262956700848175524192720591813960666168128150944083351496054088562091481675162070920938332961366570445567989591635190078195541583823407665997517573012895401792572123096406779581582253572021270323584610653559566607848884047087067849098670979618272962609726409642461931159263301954270655811003341747591770271211317192110387644730007108468104527731528370458543615073950630153663449481398787274001022040866332373854697525798117872334368777422592699148414537711029528532783884932346783196008054859846791558629536697930164188401204920276702929274108700316558410253428140147930220953660606155430564620216075534695853772561011859540894522241917946224641905955001986183976567748427863280599904330856223128894985694657079979602985954510999894525886878237407511223128697433563643622483163074697585327320614859497623745042829926030618452962045819021379583586603233192529592739421233644068205835210738068574767705910011475572784934635380073462750885973869141926698569542537781446191124879769223033924460060291783039417095039170839150304562972396935219087310989697799400716575651860649311190530244456291525437079111587480725899132714304663604280503556521066109218240105080805771303892791307710073363991581913936313297908182850364439993775864315323064844292524192794469837031053761102127935423102893516406104287243439121748251786340198470961868452248486241805301770784962254220409483136037470790980328648532206630398744314490796146903262762423657258256686749656735895504030280063126421966771323014718901680245789649219221668530121692917111826017971687507979622733003422646803618525408633971897582994322795918849361339201857046340420794997712297884605326516716982716981154360549042260376931186983997386284504877296208877191162749950087228690753290845043130288640367310969381515103296130756942704184367899411061963291900493104807483538172374406721696247576860318373256665128624449909949919083639353759688819288)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [298429941084437560161376266220387015193,914774713109143552295425461202645267552861,1023690334131977337424957654909690617371256,24978212248225577971147242550317964785070709380,921533980346104919433972309404026715353520756485741682867797858954,1350355423794887020073715765645985611782854,51428221664702167967177041978345860703274122984393303193295562,22799092311653384577741966363106070,20121814263321703611332048770865952,170159439808144519276027544681862929186,40891873363220765215667701577128741,923220863165660122450396013866393666301659421632167132783939525425,168167139327113413424997687334223322007,329669314529127012709926804134576003992,36429624379151879446610879682550683,162185288827504661027269398704780057547,573444107586053266703112926698792431144710533491288732854461811795238301898041930404989816714855622745043,18256278336133659118347871094152149,1268713578357671708459158889708004255243231,1154357429420146075486035416504971318565856,766335836433770512539970385280456960091512048845462500,136925088326930760595301629074065333222,13462141313365143617471599815054015888952075427297774672871,200237143482908529048974384255157272050238021540841,718432559876809270249559975145462604353072832388013036,751370059533708487823975280052706935849310665759628277,17850580627667980114272559278169080,289790121371116064159617999640796470266,146231956214627402597357637595424201724,304680891188065929563773950,1377628528437514363674183614191753767787519]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5143165250151507296496592646164973719388331302638182656087919502863303366459642116898015698271708240717453765325931022909883651741863922533050986399830931708180855524930927507673412864670505780280725325216237267194889505630178334573858754770418725051522911450646862163704006925469337670523712947037148822455832441612823179065485769608377923941194904704089803346389808990263098624579512667625011435098502419216508056620445129835386826954156200659917287839224948130681311895676824722612686602075429717264729374353324023300457076908084036611303455360306440170482409793439720560828059678515933800690562418230840102584581901443946681763429399525156799074863589262585494864870327740543642040387752970792384667308417831455049026308413110957681114011211388372577832042219064541080650580846168724457133586371830628358778295791427379067291399798411640322303431548243687830181971356754014099901984935040584980972337354076002081753890605626807994794882109023721490052168222965629679274933673917493328072557379131807500218543239616109704473404717220067369794795156202090183472465255065839314081027785476706241307036525812192475019882217759460232798072240378469820485026081426991063362245297950136031185538512844258097779592337889752100616056195176903425248725803358030522992687882327404541791559178260368751834533727041600750842496967414823589556024924504616997472728045876427304473816436017778488079416635782361647061809130496283540706149903460220259943228768534103556526334028292005959747086992129800343367641463489651881238356119900716578918149183547309639528304203056735267584383437387529349536792966631946504214169268130121085957120348883728099816482096473054345984351466571481535240023466941591316376446487188584384934847348472828934559499002047395177919510712393612504672761847780597016311694451611120025880378522581574807300583373612073323166417200141767873933048271440432896718956359508944425860147145609653848908703062689484790066994009948473253376224751709728226355754360107875558977453973258410523958310591824515881689343139837790436912933098626163517544939732674548499906759548533596117921533944350117034799927689153297267911942377823352596948964483450007769248221400785806583166723758005818091544095333307424490803736636509429028265978487745137703827391964913371499206666426847668072191330214250606527068157382977863160122472121677335320971025378953622585218609174047777425425578509132083060030529622814398587905899968625268091822817054638121805507514494830857973537638346739564915069893435204555267207043653327844786485583365595554257585466280228335561194291361342689019427581097915970178269110500279008693063033889496116033054455108911668490863919942646420202069578498059373462310560149912289701234175269384698853750118387026728775036651056871114177227133003729550221339976085479454878756393098715743734178492818849454414839478246213802590622204727375653906930551543001671486706422153593297449072883942915437156087179658124265522840)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [337644682622659405658518898293504318481,1268718896567986644965181799329607226858578,1679253699004284626604915870267971656987377222189423806,5546274849882225553863759469759,11419353708376821648148335770136212436941380984,28272613360682185922732615098703693946228447817711650821268026349276732815,4697654129344948360828418618604647695741878166852976315920641674043599780211345257346302955377633746363719098,1306799280828927668587889551557125737061868,1268706265331450979409166478557183589522930,19473212919364259627055729905278452,5278711741373217117069853859317,114986659662540785541731393152620207606,17201147288861444085591524917419512,38483182627593816972036795024129518762598225051041698724237995933654802035835356404139957393908826386749326466559]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2489186681371287808230931107615180439147782872621116747378085042703317322160718127002392654635076986974332933752135744806655330288652811289740157957577241877979924110731886884214567028860723137615077711233615054461623511397684688473347965813623082990915485311095382561171424639395251548562926018234599045354195764495449067245890385321178124025273199767364977377052268224511584967943748163454824386570739893319413184272050062706606744420240970688214371646139501522321782439538798180248256033240426655374521159367401086106899119728672229089216116526190807928210069879696192088858533832198622909697619359736541086832376893778317370090570420865476125166605264914052129615566371781968066021283458084503393030284284941346841541555598251340629138785849109752353021517070457668900606923029449657783408834146592932991300008215842782867498639636036281088481536020230698576019518411578701689005634259989949818893414765946258651454989076023357469191756009345004189132737451164781691853321183994853990553723073235947177627224030057662897684960899041953686335487136830178075373613983234340245203840570539780537856520987995558260544793773530468435972415741954924529529296784476294796985223925403779733302409458721284977180464486305131340830032823060462687711386566942206792511107987190218716492412928057840235711321007788553485033923038264449517603713389026137679474456286628555984869473069682902099207734282848135082523086454343966997597520356953581196112416843243520483684514172730799987422557245527583727231238420285409749376382986001439625366429974415595995874120981312975183278110856857346468441765386390993464805143333994080128332281668426285311280350969579106052302010558264627785473225891030417845024274964125131942823418142047285702262956562341957764280266384655062751448112748622170350153294801204870317297162433081463191800357765478776539486934421487744141147095574305301517084140951827537869869266914453953547409387074937869908298223199676600665538300438433139147759079208905846129106846265108034869690186962044970972315546362807542189181128464219781998896242867654265551815391825800355508237056267564178816365156312829470331759848343786148743564885913216183136093054091606029813977290564131877092756436465486227158605285400962175730084028822159132424874146882817019460816674746122762915811132064188831471049719515030759271571600705520693914581085749141175254837434398129382319873223013935524125096580533217570115646436974877139716540174271286634016288294470737167391715399943610726665677384993795347491932086894515382390578486388549113543463138982201568380636173105181982129661315212371819402322585196725984942086673410682339454244568019072150661098166044155617185865887095550306628475068294769435356234064418185097012849973387802196656174883996142220545034890400208759131959955291262004200512719420803566600393650413016498767314750029090949130431093145741)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [159524560245330698737975467878552215161,19554550621165237809230871253262033,1505488639208435419909559262946,43243523477422841977710371722764061,20446332821815833616573721490267963,252567355884477956602740941975022903137,30506011848044368562120718799249250,1341088530902253856863361170127118591141673927380901732,196735561092470088985931060166139617125,19148654842305228796392688241450855,2940196514354526195087186641675912173166441,30506001937269170889530869017255786,138853182630759479176638239588758405814068258971501,5934523216631897545207424093165297446475443219634330378094,30506011848043777960028201499139952,24989711411647997950219589423767411,232516745824882298066689752075368220799598740882535889214082560475758443732855,8478221256761328122875467329824581600920394604453064591582581090654879533654356020363544817147769,19472896056278242406129368826421118,20121933163596276451316398278877055,140912934930180958468654495019331002242,1306821215687323471287489265228174368219013,1350377358653203604282207771896474096934792,201392078452777630903065320153860841355,5051644133874994990240136027133720056542716850098651013007,7258416750036418811924311290650101030736300336168636260243,30506011848044368562083334866083732,30506011848044368562083334865592214,1364963618125977752894378819125243626642436607531655071,186104251986542214742670987780149223333,8478221253776174536359106396222963448347704864533676182524087198811313289539312223110091308638118,204720584246881338859006714030102192039,2941563158437869562961677033386,14767376976243259226904709573681068,204721233283988656893051901059554647981,140912771720077915987149649561845800879,30506011845625926320794537317670832,36186334530542978556260243550871476,10397659068773456081157266129294724810494289726321361264565,20027332450028853277756528335207060507527323576,22717804256818337164043176685182905,2618967302579933246925636511798894069915578,281815159004983350592168292084633477051,150885228102207156482906656400770441157,204985953417470412298690804401400174058477997105101,12332903467744760529116894865760208,1393964076459769102956566077935074203508690,170160007765086287672575442036093198292,15543137324888460621884649013309021182888919925099016996814646204042028538773421793257,181602328660822099263834232422471317837627230101486,186104252313358385113849235373769891823,3723877190198438932060203425778,18824324472458768444230379793129460,72155008263555686928864600763487094140817113132717621259262937977034750995325506794497076801295248756777345982463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1893058610413777872966874646648215622719461246866494825157781260139856590732641627370133593002668436064909303844299246609109734299016470561330365936885855731187854736576409402581423694190790431683462818889581935095557225531669146078398175205707720915371487702411513835291628240081952725341783961009373809887820304267730311480630138426530121249206824735318655548192298994592625192411355954703091331946775414112894665527938606196036624098414212291177650772938890175930595453840954543414878424780139292438333928800376766857082930381373669250522149341847502787408822600604575408808981604698711724496682218811190000251714931209973911515867846305137883507231285228316273827501825564257265893373427436359666982454651502750673108118566508400190576455589812908081108318063859216060149471002700066320822045887836739382641488959202491476964583280479456534150091746499182004694863453936446960900443797998133787028643175399035210376262897890901884881018345771061083891614879204403572190086836443305543153682959398682533874549832597090090327984900899130023698209626060818106670203754770782859175757474334285516932693257664180497339879775668033262932582255088053364196609613920206499184529479939673159455022627301674751522476491031949533802603799382944896319848600241292174046428392335648984618113704188735885006137683594743190138815953512154495592883444251928288507520168995467221544737782368979001553522293834790800533927836824937675033954029976563059952111287317683772443331879156269568461479646276318996169718111110231192033904237783017493416949102678799490793480157444321397287078581793395679570071430882615204834878179778705510320771902218694947478878892514573771317319097135100041344871527055153854764112491548618723995384728275848840263849060843056792604465366584081129893009646864521824122062929476828905318387864222929614612867225731466785340588658197598634731544017505879113245254942991625855920183451933188024506878433127785676395211274422443165252652061201363117213453843825605675441049199064936033851369910977972410703511627451756609175437671275919822985550075441781975364230710306840390888772384947078785969064116586255782417289966686928592394122155884815177235449745487807390169020985723675835635803107715866329328709740593723476989203173142542192052576700044459972015055904112620853395703382575606598182947733427961735362947015804377119841532212735827645146206825891569820336779998864298676843677786040702839114260071356684777077285194061420367781867210432872623315536281307122137221011354545778848103877891692104994851098440413523124749612536655020833296350650815542773361728966950468072029976295281504806571790716195880291877094654969015369673048243639229253496814662113134841583800515949369889989086991905995383809883446047064792339475798207839251167067484120132643088948469288357810668437064397661037568744540984199005160551151214230362728381438159256213832526556350189781488837703420414571768297465117657038834393981859273413007830461424071982507615425601505970219416508312894607245758311168292756852232101864717685528203125)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25742260169479206296930497462216653679831044499975552363150549616251283586369664425991,34401264578959464535507890432221193,2297891170954439507351533887498,337644682622694465540305390667305689099,18256278336133068678422324312645645,1679244930395917617550144853392937194804968439681753105,1393934830847366773858646100395923018981397,1393961418003945892970163009980745885786135,282481720757956802662868950435412680730,2337496788401443546426616946715,30506011848043778176170189234282526,1393961418003945913521901943429441855791234,337644682622694466278175153615687753878,108680367051915592263503531128601945531216954590673278299906238,1487686276389514534842249716874403010519696007903158486,1393962080670386801436028465437770632503628,421297581372115025052059153794900204728984735880203656833534632371,1524624528528546608330821050377145428484532,1034939117892495662902102935182569002652461968671620825022440381492707327108363705751894598143]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 37762567429449166692979580683180832574773562863456869544560110419676182005480265870297979687331759417098183963564092086723083982583983590058205805339857798622789414410184057940455525988543096416622770511571157430764503511969294303456424094118059487637207063532801260522292017499495111573205420662111743767108008759512107573573351333881613975925219601367972537143685494417394645733458102257723373989349849935420368833795195693774022269579520633564913339059005211109666304828792439949214711565779787241331108793199176786188189870477766246428873022445844148536803127070473360114896269335911102697377684693880762114068221377359600071570797600301090133080567106459713776263990932385335944017839477648991397251416132833530808784075625501702387998109410011941512284549527171709006879849558492727105743042170526483793460229762960981074810466013758452018840765748040845031037367401079645188895395544517840168912318276287796052216423454854650288058964355805268190601231432023029323157310452247835092615093536925484454315963492010481217911389767087269772706475405905175808590868823455707125146652776646072192139580503712025792065826266484161071570570830045839189641039699149665577779681370776839558427059426380760861778668058653246457102529328903268558159537341747047328334826670712857284359647373897174845965071883251500556489394866051460267383606137538535746846846955589764783342409223104372760441489055193703953778168119379529549195777130036098813048104365283220552890859023775407689416819353958313045039088590619552557015942682095370787378320933143116116673996424634325267795785789053533926032755279117439324510412322539959851397555078371750987647316254228784532368628750321260211485537912042622924744026608152121787577631506800115325301329488045902151937385782665397004085915731348691455821461129721824413799440782229815420090531095481759855805041339937796294919313141259378767509056433120511828457847864756849013006122894982730017039082462384177189769081236383618792660038749534942357771069995479976328354840436049689702994653154504648940566601863404582542149804795836074263723923009774580703462267369146311229190840978712124116241787987024073389287590525349773458203454941270065615777903551408052332387717156403539804028771963794289246043926505064558636846412675913321662508278717079214470193859642262972241889626046206017832089613780406935943713814856585006657465287775346563119930693930195940908978488748834354308948458981322242105552736377731645016935662988496687384252899160300842200139282294070418553566468552117690132974903752523779381234524981777800204924206979637657894979393781641817692862746474137553053450615249645429752328159298053830255735321486929179764448421067950593399381940877514394974735053866312783624828415970489406821702745787523097431439433375663497731510339637403484333713243724187538672900652229810431593909590426651788034478612179550351555112308912590975572394785)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [175391615838862574185930956338293479766306453037569,197405124166682609267432548724068098564,30587993255696332305465015570047497,13266646371565043334989264459072192851646088193401967714832,17201286002218911280770969779347985,38944762012251705233330202360160789,17363545279048421071257150572765720,1372160748022058872905624163043309481665055,520872248905605831055888397276599190698786804893950497,2858456298256038507907365901228752038339108,11240626494975706816152561358705283875308347945,9456566879094474186757689256878847938106335790,38944762012251409959220845788897839,51428197060951279733289915740616754636985047393275168325935820,1350361405726991632593307064793224102290134,119640661855513133598888466599236903773,17201266103293869729780190409171807,20121952985144014852780750177346409,72151925796941501508868746554721762135992641724832155890876848328733390182370238917841066466005876070466631869319,7716754820065617141827287383943127901741294528,591068576128544780360652747327869827196604528418527924001527250351298849054142671459112917029931322364757483335033804,421299992171542176174130124064488070818450296730283092899244123095,434269920236980612720515404874619998197996243611326494310765284307435273167855,1350395301771100469311898187089993470845936,1955681867451437012836420946025233975497105334051928587503623636264430450254590618891736163316,11770332092243597320945669447788596685297964710621589644279,170160738001215901649944657703901701113,6039449345599209029302492024541475627733008594125504125345447577166847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 867462111785353351869554746942162263113085032733693704072093882100391989592894177871448155094928790405939370211896397458727660500900313971944039336362986676998118754387355153323954083810869903253964627079771459312714878379719317886107504260198075171014553274909747016038157377411401510293519248509374637269808386135268963045411132893388995134917681666036870769341853923893550363872290198556847077295150193489031863416225935662373877545886052520062148739268084423661193975106202187342856107087344103566393688614859792697817873434354778432358335338419819309424009718390708133669449585594597260742620577864121819760423936550991421943890689555758497706375768956294849005784364567811203404546360443560927026411055119491973083355389328792864785371818401609819722155836247685020336588980457161975574612883762658824067666983487145925128108099435300736881413773407151799424845186392401333169206922141739320716968148867035654736816564256419568888940267184261564103258702786420811792662315702165076592567660456036081194229877801822962923857866872025315062657898835704551175150217044733354714772084092737462220640987546930562045750156456166825154060634096734979220602858653442097279920730431099522258797763267698089181873876993571282718499399258072637776423435583731782422541863684354764584528290014029047646399518017823701501232612906341546559766679102842636023705695365288703577132488906136404911115083214341709538670324039439801617414929189273648743395317018738557994309097188368109867196939294288350248467824534034225465903249027881361802325482166268393374741528487325761280910047625249597338221741128667434865028766559454339034343402838335767571055979665870149619160139800558525090559696452563481409607696846760390765231749344618720386268633363664299025003826210689635153198882348881659105320027632122388225664091971373272537558673273463104757947779958537050245727840214294767797847831668295932637501449705226705006267973208459173249011947606543892609209316876273216730382948059703851235043976194488360815940283332965468938630716874868166590789463306761917788856047100199165439151566468347287178632369956654532188426709385231238544356086153394090027748761295754685005852971366834187426328162523269625185216007287972301719600577339411639308335757896340520700467289534667154043458311074161712037588796281798628767211560565984568343250611264370799964385150633381385401907762054569881139738856536971363382510615712040246129507098418189167129132326806009572103419255384051006296860436029455064511966153397731192835060846098410327579186847610139330609260127599989286880861631366977469958429680942629238601761755141534398911836098961014159102622308149681868215575124657750503936795426709342510461267100037890520691152971670820181147002937844061979928520547537231037287338072643388065795946705121739604096837666647773537366206217881034103567539577008354792593832671154235370133213206489890559662717009437622484635592623768735249582982193865318042)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [19554154459808751045490203254072364,6470808497697525659752612387196115909194171968211856349532308200072273,11419293824663229649721383335816737884258018394,28272802080308654644038087393217410818456742111587788419319571640224359632,34400957528726243840259128787346695,111694650957116006356741573428511924901310845115220704864347475,70000501414310158847266985894661293568243283606155045570024695651600312889597097000359949593747760468,11084312856437897085170590507099262894285920541019777672533,6470808497697353945417670365255258069055552485852156506085214520911243,6277853105445857475259577857656606764516650426424602764690,6471140892631285042804653488922539465306373029454615917189506288690582,434248607442016037676606395657167620032924208792990393446720652664695740212688,591068576128544780360652714730818235949446112036369585045132795436506117880016731430664565445043592509673953655105021,304686352072836700132091390,50423787178602829500235408793335866277144316700772934709519871]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1135192611726946266816540531273643938575676778475499800670633368961122243545328834665778850814705192722178892346262502720490554196616845654531121304090064922203693910140276098040133924130210421170186703326881139712178062384724207454088239976122645649949473281337785345246909298639691658871683558820493474085010295869891673866327791182135617907294210860579258623446000160226585207385346903672954893407349052698711313366345880001369894951898631793784786236556695784863071843783880131400694163325546946290901113994188483574948351508521731746033019071996939281810305211753866819498014063720108555595779214455956235170176356001374468265892065763073534136607630801752450957293883057284542930456998820053620736332323546479038142347794567989609695105630945353904251554302773004944810413792132870031213325745556491213660079241826604160001845856743443259830674610362369574679323272615527930651380932229675159877130839664870120876110243942053446318905049666325099379718436797885089002165904042018329723665565646096442641897054328828972500639846304965475960238811985542753899273298135520575091899751796192710667762485343421353253462338871829716609490586604151864311455682553459761208910247814709524932834759896556696386106801024833543469149687901306923568795480616670627170388220055729445858339571655301055323983843523195908799056301232314817249913635099973540591008082881858946574068183359243414759156780595000240684065364159401952469201934439896520983103872116938128276963563312062777927516061402939636207785358589300218332428523527047306508792243309599715764264406414836771042314607178407335059609227950340355387299678113352328684751688704788019890590212583525862109302533333779360503734259834879490731483479779030512176455404563925090317519409499366302115133666345599214327633209643499505868255748334838666946031557304410380248491834102016327785316903544377978566635659978455112535912248756001903550562543700356985516890428167438366625944060919688473746953794384155848755242265608814093797188789182878927463685884564485927789511506057047320112267134970656563420210487669445191622473838068443421526026079727427401429466813682378138984264570083286432447945077857982081545888613696245230680318147634459837065998027066243092055055464195169115273390750056009737077956568531575234498329762844570761973917142952576436110607809175017148828545490130088670709618265656965062310447537164010304659075693534639726467657207482618150382251364366944453378736696650106642303900053562664021554158228454317164519037336919045111004479110326310249251740726266085815103861012268590564606762304377989345530221755639428419086438514058857153717144804936413481539017741592523356765835406955392224652037155782596926997409438381248218686598856878296009022447349488398234569674855447267162773877914372601855284694114666930038331085721801387563507524269004740259848210092008)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38944762012252443265240331392657003,1075147476746760331226419502355105159203027626307857646161279504519929918478673950915448884165268457236215,164064755065876165766170552690764055188991575172919,1075147476746760331226419502364151968314400697320427124145552229483002832119394893611955920917824574433106,8807608129509460690444832490000455027547412365543076548271510428406973601626853490578082321628479979564607482,319035490681695972651577398700385347581,2700651024622331114591762686637445474789375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 18381988357611002592136222804663633445989189394293116149414672227377898184655422867222037425801032987974399451127962083200245974767928557672911227242768631061677262372056310011989397308500697834279687611114678625145658511976524696995736582049288619255785200002763798024835815148114479618552061679949300016209434218408125861300648862448551634890760037709311275232996833269633614481096371473733960822068772327612562239768296181716673753744173663564731819283310037503573918017477132198974228425274929326589784089788164134465822525607565607660590306634098424752951178656435155375188185158837756603909138586065478545182591156655622063274342155293035631370425576765647489934561755200081382349568473783365174410975899080899979810907720545715061565875383009602702597591390599127500218922454111980980201268243569805591908657285739338856193842413749061469099680760007941084429754458988243961982895316933431279792649304149680623141853045828647042250828213568077992455941834961018737072936869275409861598244257939954067044588749493953821306632934791073685828293221721896954658583878867053922477637263823063405710687018855896716174935033010815114992688137545208423471325084654878797252202564753605699834893414434909640236565054409669827178120611384648044102438485737624160759749080585395365355447188549425261523161753585425571817540037601771997237159706253418068485678363241404867939113625434322597147817198604849587403750706631975281982136820824533866474032006198932800011531417952050108047398410452969459526825635043568966143213289377760243866792831128507342157204381499021584236332344237673381499640762260764015740911146433888746640257879451315949097144878111998900447320178947231857142058882061237524158601652764310799750452031799060937443908125322273123622299588601017576638967558445796615019307053121186567444815201495806396208289775090893117312605803821100736136277680719994336072913224183446938847852149770946032359881612819659651859467186921503502606682568960855258403794486457353942699466441074111735906086081056177647738857490249891411645494962254011544311100411340797375019897113891480099385278909406568988402309830339367845576739838472689175431452910268829514666027260221104006813670115214644367394023770286292791715323161203020304006624628947173686071046895167812131575950004736525052209116867015825273714740867209082701929379342161529100713845497345949445796412137802045220842830700096556742142896568723088751218974175438565286765919698359939190025802517483195098335844092915740639585971738330540287743912469386278025470265279409636640659817997987615108282481744879513651954111533252993609635983620669118532808177527904486202277714257686962550903841056035382077874340331844785122211757334271347781544864846787419887941359198030522178937463262687644932497459157497360552280552334752207536570752346383813079382387509649801151650537283238120463948263743800643063166)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1436881191097197457862408640320889276559123451069704212,30506011848043777960028189687064597,290171714524713998687184919,904041075565377921906117698301859367216473538402986008,34400957528726096410430524084168731,126335341539611286975273477426781062008291660114237478476146347816318697897835372254177308,2700651024622568861946990829236216427816990,1393950783611943398976847183928390371092515,159524722742292014902809082823841163300,2198832996892690588942999857195,20122250090754181502035651380160557,22717804193944601282332836420134961,1393942807270353613429073196716099317114931,18256278336133068786508715369539637,616655778060912474394547854866258172600514007599032379,1393964076459937483353647823101156454410301,1524566032192485535472954087621601756719166,2297891166231496493352251140159,149555026204089692279617155246125066305,22123733199025726266934592086947026517969446981,1393956100523966182942823176541846603671625,11419206691770613081462167525221415474873083980,20446451717255293473909913005107277,36348544258338844324355649970382926,2613518133384937025675110008124862416660562,37930559479656249567316,37970849813664483375029323817429078,4753999269073784573876480518231,1393946129366549720583935413966923155220573,11419206691770613081462174756345092369017317470,19983776307063703400419200503657453464948484194,319034922496894649172777626191346116707,36347989616469513300632329734072421,289791500822561956476607513468725766246,329669071140211768447159828212205758567,2482855021561657932582475191222454838732905,11062215080894223042062364382381498169832286321,140913745711578420824692271570599323763,13202983154834619880150720365777813916434868344,1267729188228734577747379726458,305886569966500165568833659,39025822326019093788656047695177854,25962128094038233149460105430837375,14274088619337943634302816026735542658883168386,1742442458415276322546730273846432054683779,11062481902149406496644640757956538939677911176,212690516020836410021160769756261558409,1350400622172083952077447678711702598822027,1236055111683270488197654453512067244206221,170161630466852544761167127295084996750,9411632335020900025727687879403665,1312285674574708275010023908698055142746260,2314074303036024007701053567077950998292634,330333928368538962083078478170904176797,2700651024622568861944334498089602252384421,5199499298584370930953417959593,3179181154470630322318047226026,388386084032281579677873940892158556379466326490668712815772674220,319035247015451933343945585107155921074,167497332071614554076065851949775333558,11770239292735098172728945991197003846673093949913727346883,10660992255356860966833104092456418556450023620,34401264525765105032823350836504773,7293415970952355767294051039823568622133937296382381840787418670278857,38782482959815115313539482408298698,25962722379003040868005932969011403,34753566457001765000205591243335855942991116989399214265510099,14274088619338024991769347297057752874228426964,742365745046656532433646151200736955153149967227529434,1268706265006981943353786924525320686840029,10393241725599221924223923662074427873101129953,36750111991715875891429,10393312501007092286119866380160614130851621100,942013257093466083001464919707118929455358,1306799277502701634944726445852501304191251,3451243452299239977646752326459157969972835558287234550177767635921185,13631037151859157076774522910157130,51427927413588259893984844159098815965541833156334055133391183,422939871072388906971174101753518859014253158877707949628988107111,167496358505978722265632027459172968809,1372133491951551541370969596137660952127851,69453588510943374105857927300843625881546575345024060025960849017049574053131969307281177750955731356,114991447024350173426569147773287704989,991017241000070684029577974789762752227742,1043077812656578988831793395204714000423698716708153771922746800452177097663845859377274792367,15543070624121710491654178428646523780245828888426970885661930090749190953245289785814,70000501414310158847266977753030099954226415267018469847952047204070366657704587848090046168853228003,2700651024622499508287619626080334317726180,93912230382827713696647095873020366250276633225701,1269182646063438336589426941499088702226537283003492843,679492673441412415451304574742073050478576130440833520,164843743828624522414027886624747858417,37930559327922571192822,2814982567588156326197387350906801098926586,568963797081648120675188140448510983221629545226437102729845847139667171496544687679687072857176578042364,111667484618773679088336419771610868223]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1584114160169838843958844278732801048252999915913080035124934346507808460874979624148259858378513639079844167601899809202552288741535706561031629950890360801948122285761822547540623896707659699103161460452855079046726353625077233825082970908713868994910459583736217677650491019002957268543282612653858743343461370912745685272207043127665259225371021310307417558595857051615657678946592064990092498567114884805774146746583924803315705539278781101517370411401556570712759012451936831970162551166943330481584826322622384098807342827702764179756390681820278891524069851849270288018817041351314459353896369435894082791759772123886332346637972846430029607841574502181966330479642275641886816703674291224420824848765455456903747438487124202886238871546978154022118443772665396426743511982627889027535524284914541725856796492202935829857888509223895079340829321030367734556481773036340244841368410739837565547436672363855263132336078226480993195834421467260526398204668080887599290704292394205866603850894883844821233314270467425469826967104752359257187652888634583372906064263854091851998720505144685401847476220780011200468545987643351587677486226166236960282417289597698861966563181818302561173809472395275445215108683427992506725210586071053299292042793239323287648559932276050884806824849813740086066433692241150807490447055940633932810805381952519293581449338450820316314291705106657134983026820335645946674712844541693848368968660605514114508983317861089132910155149255757496837594324812808516705565759802252557920286983914839066175198567375101426913312730456312743925008519522256496626591384175378927502372359048443331692042740387537455347083390720219906359587243153342468230630814917477235319267485192960367400558632565079742277905295392791062319146597392396601164840571808020719313290536576455822142043340029190826376720859111090823460073523777559955827707195276117831624246728954434074925119324327960573311300635206372705061246374972630912545837363099983846033282530174722790544568887223939527670695285173513650688899413291991504729720625735080632287297835853105030336557262180063230670502270400686626015013209131659423959081389409739395496194086401066727660539243214158217833180472565489421832305835574992976709608472397845514043105642362992625788035323831239530317276341108845439095990926462171116391632036293763197159587652692128357653734649778175900325809336209154486880276799362573740992650441402891084295681883280701617170554526828915601306649060233223705358458698525599535310516718944030008289085905923151552020001028009627273291200008989445094270720597229851945494860254338836160716439255123047581840126423201603143738159963675634801949950887113283748184227913349280586264701628395849305001006530615435279185924385032921027089216680212635625485891720236015302722715355227560805153911499964462366438700068926173094246504653445036099740318862334276599713596063576754316646049873632370248558171957618151244523562422689816109554812791345434842063540379127574247801328548946270802651803347044386303391043997311994565628016778768197449558879496479054236941361642151503074769034727718100254300449751515375304519841442569193657257990995735199166191136376780586997185894217022032000422827732358015119152375677720747504)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28272694240519776354527525678990191252290952956388730526702389288050928166,85141436216108161470453413581068330545047111510570,304683694895006758135671340,6277859091391188464404209551385939965498973396360602626607,30507170559920549075961097220827698,1306799277502701634944726445852501304191541,17201147286443001844329123433720375,154872262983045312566622359407538514492,34388352111407866849853,7895405798250812106716934036730906774973753918,156867808887407513103613350941406374466,11419359154222703137200339343394245258229951046,310727143599617568053799509,93911516475835858951164075378335909811463675226751,47375868976515513854635,1904751846755736103278126328718836765066648340290106883705142666439968268428094127,1393964075891792305778110525996418533534389,4922353070082393895314600864440,1393961418734221636666578445277101408135899,231610794641870398896259533903147416283381639591962009358547855835812004932334,3451243452299534240743516160160511919853998638792356411770401190423348,11240517593316608688813128459157977131987282743,37931063953180034968376,37931063953180034968377,8544893441282695076510956450740675768598005703064174720893207242369890557501943257611930553658222,12873923434207370923425086677047763833776506463918190340978,154872262983111804077141192914364050294,1077387221488938135436977003921221857383348109587611890766004420013796351241966296386475327059895376784260,1043088755224796516407534000289771183416267470323853980328671362481871008856484155888762989512,1034939117892732830431705695597076135563798512984237226226231222470349883962441090354861157374,127827371942446569519606910896351984616544939447967111302775588389199366581408526369926143]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2259573920719216623109180770776207918785563991344354293457315032059011436584604197294266631423831290993687415260400665889519333188719493529549966166447409429212780694756904159673820209056648250905314763212766080193678456567945460312555275315195440153290207264319846640707750604258143004417003298052978351550847916000717123786336042579977091736508089094792617214795106343822416029909645790214340294670595055619454414301090656018818909248781286994985014681635916299893494181017316426471115886373807988452544486470189185690080616020690828644888077559763810444332060331129155654686308070636095700627905115503986144741068678360680426124161797025916353434288973366872907422089949350385446231045337391917122245584014298702201698985107883279785586824787732014315571864304772109848432803536124077159076126179991636059621887379229023468613312903533491497839960054859201963820891827665619799825231287600992912341044801042828552220524501107521893653038839821760931035236448350009331842012931397104049265596426591708914455065112507330523346351584244170149637862014148307582280548835112165569916148354653745298310838109873046645378247359143387193426769368347757884523584410923308760115648598457280187252464723174331155589369880947397771243241498642887258246331122117056497097216315877346486667239513656116754807326702550819316329531043770436508578414143652795014295430371141997789009387831742287450982612339615813593897844054541536894683541157652502751714008160134666715831269828616932548068147151458430849946699729280436563227035215535028718528315662698985216620314103115730784267446841685369436067748449970845290579504416232575206191619560598140898454885999138578040617861370224363727385536905131220819533559345923428288968959019231426593177010168481620072497895419632673055769434877996078554183670634815084763508970647493699382722541176249625339220044833806331201394287980974629323616707043266743898599651408345618196967136098483216530539312718743111285567278592561465060092844206327882755751842472951217571062066040626224228141961104132261404507385708009529966313653036847484008572546973152175618994271423399597968343197924037487227042953231758587184281607619500325411823644393310724251594754530111465485247421592987675778726918790278441756218785698293569384124739382725123251225028862943859694675277265254468559359406204262249758980011435723865492090165257798145405537974741073309086115622230740833164548936082926811217883887387416703753981362291030624420070732923166841514186465201863292439894174221152935986724852449066120247414765206147859668364123735891873394121260395076031484993728533251317532907374108697379972142400034854969421555666039618708627697734599629695609486578938667920108126457433491177185019533571565972606371838259239813010848639138467169921766840730430988877301096420320981201848535808666767500919059353446188141652984510502970752257241123366715693615287651246267997524257108775233935893269067023301418010368449287498888876054266052393575692804910)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126335341539640238089807824169564957915652766894620002967452412427783377655762322863533066,126335341539640238089807814295934497291343578267540885109242287633178813306120546946231543,724429103592755469013293907850486674052994440163339512,1301387997877779336116382485652008050732284,16020937708524718350803048476780192838375541457250692519539699161334964178079327600085724471340365,1075146929833881409869497848446686657513070088474654800217318958886182705680592499218533384123495271738846,131243521708237476790710186577964679872200938534503759792108591733013913479075638155428693284575358456,6039515169598298548606482181507808095483358227311952299576213767761407]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2301557164160495991784304566865984593162229757805399850832721029421641015952569926990294158845111505677124227799607938505117384187641833159310049677057915261543997176952244859385415642388894058981253088837456859933866878011116433288061855807698651164184924826693075347964916536364361288029586816864003921505115538189171074156562971860035118221368911741238256625483610043200664744685489554177150908039439175829716116633386900626396258945787283871195920824170472969895637963082567577495530765144761727850763982253653125160685265541311087519839339375001665575410058678643657575030114074076690845327076454491583495563121150849946198653932122532447718922192085734293832673558981181643795568352594340883336390178334716153656476704217446053653848957962534322710316994454369239599670996195541061117692069545339361653363500666994324655030071834357443849639115255935370777385328457919519512631753036196576218911343132090275693169120959316094413398288341041111367346933919010285697722721456796507982331502239953197203593674851555277570468286318183950340922746479317423748320265177841825085399989239057562269332712477953758950084178715162288905559506867528941012967708994262731249681417048155838332812364650903000529253880432838909184004300165797736746285174937772686202931220546116948057124591463419694725846828702327810386477029951418810351375598119943114509210274112572499779494568183474485783401695175827675479903741606030716129343425981385245233198004147071512560193275613514226977069721684890473597281017101106492128602204071497538527074709496885659848090780790647318426821368694921635336464166792837925942590013930681780983495591725058682257005120878608923859031925346099506729732947818551488462784466925800666355188770106682718577209826494802720955109533316393262287304458777067481017942452273086901377079748010602471054553806780158067358629002468568063933648753597788856773951553783869395868757190846667617479905265272322376102302742747721934792985871076935551774530790616163300326986791918862899600638300554425128071669785355419496920189611431425124197135693817241779325932870733838079555829630799092219838739360339862172745367905383341395090744925468136716876811440170896157785046320746660405623834849105489582389957337073267550020723796357377693019198609317523274460589023075218885805531383844545318060720832834374371877659329933606865103157942878277323966462060388548039950164987132945650331691384109035031645881002481071975698130974527663735592368465398326292326655803502019720982265853056316885144598033752042861089720676298024752418514292721236505426677253777076930985754856211201661424312636981386768267100852519606946531805792264614135991540935002826763320716512376551919927063097843148066894150719490213741106764528062789490771720295244270902826253249546610340593318765460011986576252832415907479523186694737219595544222066216652687756158547421470929759460)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15421794621538115001197242956046691563884714143986924451811780928636797863386901753532,1793601395615323627926813462220047222470872905443729901241953712668332379488235200,28640545140307069604022170619489988,136925088099204199456487437825173630662,18174940631905824673532203854999240,110289389263160433858896915871620809599860907503050496974368544,1786179843303396051188526189910644763317552980249075297410283947875779531896303419,69453588510936909207452596277855973264107434846967035703022334148532841824636198482530948369967329134,15421794621535464353131202354294880710600901838629809001563565165270395498469544537967,1267796897372854963003372187504,127620492594212726163245535252710436723,50422389482798778745867769901973143123659973818560605132533620,30587775367369972208587614129762167,86237874556518522852129125224779532046080255045602,19797880099580583540143125543137251,706460670686598482357828678672964692722848051684290536,568963797081595157739135614325096853324419800821063974153435588327476738669477975259230078183689389453290,980097632852458198052313899338989474689004,1257893375287558316362406932461,1045467075737428941282616882077100472578031,94535416946566353174457788773137985564482382640671250040040742311235462213838369569102695375018977707148737311389513331922655154205836292095]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 97473398480869202697945343215692391714486094430682212188536053167031931723600544537118891462445340467072914143487964367526425076339530079679426670737930938627398406423570938032013707833585483062746693434218303374016846436749638043662127242862075047858490580549470139807258832539140424155317951767182727112362096748116481494630283178098745552403049442269902371732921357038930469054863709473442825880044265439387347002610860522180969164830587620885659926724853223615089639186436640586484993772227973202441267680170487311219437210037330954851613168859078912348851630569100060417535595994369480477442195049143161556549242798440329458579361245418001264014057476788521834345692732577634490452721592724717980486996002187881728298224272884803194902686090994274173748764015017062041700523019983123860239895178896579016765408427135226439441888682741777464452009166015876399788779866719522996091223757658655781858980101296046284554372157781059843846416709127970931430873215237660331751372599035335345312027334660313802619753717588507396072587862984513651143025337429461322241104156946188454228366347366677340172436517310695556429021569901289195143937840478379228963742996609712348944925470681904170161502455371873026007434684613549198385945472837767262209090931035977332829184462046942432467800348771006717449197425106002591791497772333841974232900204472945171974131917197027016528437972550680151229631020510288160001495720341193400590933110163537338698469390111855629462646929308682487428503236224972878453812754300719890173093464171980398950977317712066177327888579801902982910260417588521946558392348687908792397025932360645116382921009053115899802282713054605472394023329352062422273079534503901151067399744456930328157453888183235578755303737754589263707085024178940246969826172502557391699079770753925001997994777256829247077046936878855797559992962892885045436655036700065021864125886620434130305170426289046950452886899269658731154475738437895263433388911355128086434796490456129810563994758698782082712985808327035909059253834137984467220222499913319991193791851651801619352440158977631828244814307670355028575006071047649656541747409897066359514776688321437758727679655747549569198634735864533456443075632517944450409418614005615239595499734245629901667490578357926266682227678553274951865717488857112307339970234018972477924655396155379252671048280876025220275109747086551591959162191395049639572528718955665661172394831394948483370938651454700738827755610200835860335034502938542994957300315600889144291673963207130972924752365964964902117970305386166733313036016661584883821414933275315945833843248630827998192954337186275489250345301762740176451419920015483984956227937049872880838819842057659933512224920531572304108759503310135261765053060590538041584633928221494809597718522716729313502304925048231771901787867457445088410892667166728551596950501377775965836833560462812)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [418008782189644235735968241238577452929487157027991919074766336161,171958839053597483061979727964133268956331977530990012109861455479469171903961042699898226721883074856977653859903018617008140478,50825325646991137737829787208894427934895681336237157408944383,50825325646983829961990620876365268268567984869477004729758054,8478221253776478137659066355896186671138990363811048280891231164709529984185494850090699245859179,41216391921710319635653171937390956,18418537597247869988723923753775471,718442426752504530821466379032330062916826623587758456,20446887501169835158788653668381051,1523600851179297464159000846233852122087208440222560644,19148773677288656260898231025250698,69453621983519531880665401986254386357230774235937155880684622380941414004493967925267707481060127118,2700649030780575155558961802774525814354321,13266646365352813855458579090531900359292179696253336662421,8478221253775810137717083677283335135205674327087866868240461657799981053535754174232094381814171,69453655358316968448494150062802014839983370224555349086648295239879434797666328908643486484968616423,8478221253775810278531120360833929542131632414182655030056795824340134786942078713184697282834920,4660955911744632037221903626540991691159261597951685245917716385004967234918729823409139232944143218092651003,110287452218742949708540354968509963145977278970754853520650751]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 100081547320616267206215728223459685184367504445840234201331464770553454604542615475716941624945596146923039420698211574694279958627901845715747075986857588204250690043350743539068675408387517636913598149772526156137141015017922322034846212079632104572628655706982241091756772503356976833911047083517678541611655704274177615593532658138834097947101764148970611760238961312202308418415271845363429240356529845166391901923264149391357618400868371925183072666617677284883275499023190400621620026155375438062874944828998713653785845313963736241352891744529999754796170433874145463022582469837782838178499121824065100246168974240546209598063156968417463863453124066510817133826963449795195875656951999905401476888819474730900755587856664058488773817066232218744318248883983529313875501559430134395142285881517066829135585152542262347205049723970962379304077244968018990169060860268726882638808407548584128888863772047029342882932804145720093500634669608226832508298896486889269774525983051167937259350492369761142445026624685237208960960952401530697448740326773617454264120034183946579859471203569621694260496508626062626198655729652384103221420062830736358552285650392715839970615396188541244570968505919970265456432174698051509821180726967515118738093194905796899119503862389028431767866618076961257933298716552854199531109159760650993700904865117067672583186481619820095750254881322070567508569665938771384967534655162676049687507067278612974413687582333367630298404629395687746460356509939598400063359487664884782386037130418640436573621296858294495671265842263586619876187988223171295669521506275626618930019926928616006372447595518769637772372757126108442040732003354027833732660038278416934241998992921023340918018986808275845797177644456563158850162027763710998664380447409369149997921655510725131218266368364206008937606567887232093215105842689588623200966512329205631189146152258748670082819681156777815222407266864735014827425669561431016217659645774756025610692163572862631945291512865132793722222265749450053039015036007481859185122846967766863998495852420769806900057721783784457176806778238645518013783622815870164146912150656780249487863220069711225254559443717576291462797364199600513923274009438436924454521565755283119659498544517513072430580114342278872560940264733184126060804792700144299587902880829455308867621168138759686400622336561137604962026739124790268779052574991502186824097554337987168650750293690167806052678956709776641475026552342189892150708450404978165097203633609750331407457757882839431141655599156553568685300713604215415740123678446850438064030015891514707422975941305715431773423203900640463630070063646648902962681311028702258422734911320171132355699380588713372915305712752557961131447748869631235723736230584822540294192250973622920846443350382498864630875920786555682394362357891000818635815554991171343748273609837910150937312229310323001077415738252232927764000)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1034939117892554948451792441074625870996786416880843123564509479513806284269286891796517991111,2416733410593332912086616519368,329669314529122167855928169017786348234,13462141313365143617471599815054015888952075427289453179602,413056397650239148307482095600276940615319556980130912444828725981,329668746621644803128851341654754964191,28337225423931683943137,19554471407518985271453898510119711,3486192702064917745756935861027,40891873363220765035519320851723046,22717804196364962093129069918532399,5877887139399834095167569058277644270212371261613808637725919943078725,2700651024622568840187506703956555796493128,1383005125890874026729080467310815207747940216016909131,37930847710032398234446,28558890586300848794970707833959249,544757697290793406114646209363,1030032611427781456270528721748,4462655056206179582904378732360533,9817716268687806984867002312078166,8438037046664407810013027960927063,114986659662540785541731393152619918168,1030030192395442475917340357465,8438205430688857399929539855496026,110351135219798265520926444374764196990461600346971,114986659662540785541731393152620213085,941997304490980361575148369983904894464862,114986659840813822900603067730865271649,28485177951590149632866,35569592367023072588644,289791906470754029510015992413751489386,329669314529129430709013854405904577387,18256228812486867714883781174866797,34978143527394735666030,36750328120520745792367,4991683760158766782167377425264,33208120787447073846129,30506001937267399876005604162712434,10385792185696279496119899472376692,329669314529125802308349581039601464182,3486192702064917774358735532919,337644682583045319678876023686871757693,37930991930773590356864,28558900489820129916229593095517057,126335341539640237206384291780372793124004016523160745053710463989973898594959222217225091,37930847780401142412164,2700641054682186102650049060615060240053125,329668097495405803446418076383692043142,2535534551182082530049950069639,2535534551182082512453469057928,20771099034820106187076911609000841,2535534549853646707775576322955,2466267937864200616824158139276,20771653644047997377359677001151373,19554471383340616453113914354938767,2700646372324583594187187975295182920332177,329668097495385254659468082639515792281,40891804018022546079762975434584986,40242766921588976751982916153127836,329669314608361218967845431165408785309,941944796090825178293905117800552806495136,27894738026043368125345,38944454999495332574027354762490786,36159455849409736717219,45677412808762021742233681305172520718357841949613,751366040181198355249445651310438463997031452672373678,329669314529125802308349574435015504816,1030068882744613087672879592369,33208120860027726181300,41216391910833382162625612026065845,41216273064960471637612154258568119,41216243335055682440810580035613624,8438354007676810980761347649975225,19447616548623877606542388455408763737131824058,337644682533533763769576553964515210171,334985658604792935447676625533161550780,337644682583064668247518231704147440573,2765985239882804286623818176166197327410110,1257893369531381514243792286655,37045439871558485652417,1257898205234551881966018999234,8438344098112162747599562595742659,329668746621623042464098304727552996292,2386981745434548960166161265605,329668746621615788908748271388277191623,2700641054682364375687407932254452502344648,201698645299942420909618067737030568299686380811209,38944613459446695713587870778897354,114988526297878423198064222939785049035,329668097426052147027198375453375706061,364228836791055485127356282627592664014,10884075935245223430729421172554856847270065103,41216391873348564340362195088552912,10304662483201372620683320763200465,751366040181198361230971632342559891938062422019519442,337644682454305604944805254065981862867,2228529045707235120633845756884,114988526129518577560032527385339933653,2700651024622568840183374525089901659665367,941986006053016187371786590454688870839256,8438344096902941780079754068210649,334985658634503497718475150456691209178,1851285632130309276821524684123872390919131,1652313475330600960702426500729174214061234527316587484,1505460823878492561062335394781,2373975295374458519364957354349688221447134,941986006053095439713407705040205973664735,10304662483201372620676722619692000,10304662530355678051965987264771042,2466267937864038469641897096163,2466248595050924635571075265508,10036277337309508370996634897422416371295466470,1257825667914451500360324920296,7441662770544355936489986547968944038233187305745183937518892520944621,13470597561009150809586003898015605262054077424,11683460271361666857865580508361713,11683430591025788356838132527182834,95710825660962505874678571032063292403,11683450367841352574823381315367924,5787361732127738496781212918785426049963796944753671812085,1034939117892347438171708196330262605339050805600014112185241161027304525781753769345713026038,11683450402902415421328427839960055,95710663401686885586972649103479583736,11683628666267777296125239923094521,1034939117892347438171708196351654968151334317857757823719173664126298106866537114690174170106,11683430591028739907932126930580475,1034939117892732823194700118264813921271840903357732823479995877626856874292258398697982899196,95712286034068050051793005066936660989,1030072509522072030516449915903]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 485175343594317859222141499554153232670192471609115784430939749576242884938541577950541919207167730420029510226791841844064544802971005148791901856032438324473662009819615333019853427830116895092685363064865105557191679371573247388606410269152629475356571116584582641580716421866839243460143755519794841951621836077266854523597332099844385639500277261848163850600066939038490787178711951016853472851410468529500826142265290968249483119162267378267495830580509593052443165749495778692351859382748199039279191952936145096817081438940792047546357534777883307489357725759510191876338855002627168627882893123053783959175089085106552128728641249672604130313284683601320901623225823264408489867251940459825485976728910500873165607919354976992757156700506604975821738130008859358490063989272681080629548639829961974679930311905162467520830411176496792201599534785006393202747456308603484791389797938748600829548903288866223702144984056778809451761167101138386873017447571770452363928444943224182960579060559040554602342549217074347357675853241204997810746315669427673088061238405900556023750002639293350362497506927231136243372752524332690967419840215867919293223575376226438665635820316256075522462847354263619125463076900798211830890077720003744647497693060268362766790649748214250520541265997270255019760359814725195660582743003145560100646891680961767835423725741628240698282723824823760949152608047427997961485723723617071552864131402509319622942751868086090878283089846696248483324828516795939408602417292936420452217537970876792612994639154595068956071557386610209453470946004175959057314542063828251270210552193033070752476795794225936579979379194745496812328749958738419851171828521246333460341554480223092357967640514372100464450655377153869681134324575035821288001143128391768596024815223188091167529259347604016033072421946388211400459172273679895162973179673143974375056977938318879575227763033904971601218662671161563897680303987088022809469270250051887992135133535484219328080056993616069738187624609662057742465135904683630822878419905579311970474133333677187500082898742308218568701693513423852885442059144440369839893201658951733911237168528261511959401703086891164727856406109265759591560829497233516411137060157110937475008411783484763688393038440368347889181906643034715496704219680410055776203468639194600203503708214692205943653688623606115156725515216017849536081163461134255697604518729796517028943913878499781256522942403213241610510025148654309687807344354146601866333902057746795273418505107868200018972652298011552195341935858462468819741426108505220621629719722323721707218480816513720127267224797067904308227044680089713696753970239059193572462493295797405501572529592195621130077454876898465193344156924203642701988894926947954258220984009352441132207643898249245935249862788744315377427150104104115281923836507654478627605719701322827756297745241333257391870288627911148873289183049466278834397888931014212840381234245810827424292601716901621303231325951966417623553239720449856738198594632169868935516623664209468647431443166570325010797026931109968623210873625759397998737968927263620538914287280769437339451889084761526940397125469722402152424867109923357704571661038678962979473350513410389672265377843150075234710800027403977279690977585003861887270963885736790947346602754783381622380055754801303191419347241722286954272765163471543696356257757838653721709863441291885609714222025743151773702461918712476930871822815310934238372644886319819326807653074789812235611526755117006200405981239761006383253269523209922478604877993233480384837248553450389003083646025970754364595279177762473236)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20771574415885778080750279213036548,1505488639208309305916726490118,413071665744070960863428129755864266716620748868014138644607644776,114988526297878423198064207545011582057,20771574470284930701705843309130861,170160738001215899141187463679402685550,170160738040838450110180684351972947056,19554471393010547054224503850251379,1393956765705782412622392344930470832223348,170160738001215898993613511089726272629,170160738030926464658829193134381577336,20203666956652428604120438751736953,19554540746666966273925434166588538,160190797796729642067047675939976230011,165508440015948141847090716670394217597,170161387127459739248887528516135531646,20203666997761072099898176790180991,20771574467875786484125730198893697,95710825700598347796563787760817190034,160190797479783141200714668486479688851,93546855011641180779527820121407010100025404011677,3486306341977837621598560236702,1257893374254108302674739442847,86237830053021469905331138420892285153176755680497,15421794634203095239942926103283530054364849002669433316592378664956905042420516893944,10036277337309508370996634897422451557278528761,160191122384636959569757625805699659016,1312285674006721567056960403624721289688330,126335341695279282907041925734516383089004651118059991466634058788856179498468801853371771,15421794634203095509572012459938406782729486582174284765317064895117153377832489039353,15421794640537021839238516325014206920044513075935057551960504590803078587452743595516,581529036347038422503896575]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5948136324666167671660781102713612022144936846990781018237312383266814961484347732000665183409632846376377995259515417361238955502444195693518501391338013115995115093779027591469968357223083181430955250866403731722653252129060142539421036769974901159972046817855655769845445768565091514315150595232022898123508095297370974579502439893753053660615102000782655767593625561950955012480801695747691614245872074841736810138440728775060827513822958905103851456839284553036641137845619533662045808512431320436205948763902729010091319217830028483450854987125838121108698012728557456526009683061514365396304212110354775827016753795274659588602757290479433051856473919542078351187226569119052732157474916089716164284277509516809390139070399309544419555253899608954745047752949430213785746174621819861627989111919159470405271661136719795858020606367750459710041634550669177601238859916560430397640225583359701759476084042658479230809086115112000767556626570127855341270359148989561178958203183512913655147203473083822944044972096557952126004920273814011280094989203436430554685481107339067590344763266266025538624998980160077464806176610820195842315068916463293215017982491979872664959061044507213216421710214485885291297303382521602655644795601299433879711046568664130703836804842416268733781032714316305719285286581365319320275862610307657241122630204524011925131585004658504342814358678547018322881964332723706090196627451550932037418804423738885687157874877807464634676134388762318127628872644548466015644549398910456825184267866923253076243416826924367728807220828407497334605699172537695690404170052212343687617067438088703067386170145818087780996447518693589743847549721622539309189169472127739342227666685518994305294491375921071122555178544617558657652752216303103157626932143774108249998685225596651394745455354364638149473032271059119570236225299018525695707414939941374716035831538765889789327883661893320219973344487617647226862367679169534350415602114367198048898683104293413542892874850959734867016068196769367482879832589264345742520332096525673880304277084310005844621756200534289887562197575561958243377755010425792883598223714643006666827671562803291114868122551253308768282734850106193540461700964563764232622502507238568852676786580269280784676839378804674513801369277901522480161914678239460717290318888845627303114946052805083507253361253043669678208270123124359311584015835796821408326577261951353073683269371250066348057973702238381987618786282536390921152502547916243099744848046266171797367602093856842513503241558313817728902816487858580245473920026779657614412630805485223753468582000684562348314923043934020688019453174868288946237687640047977699499126135101185912078130663275691743145169281437555992875245538872367034199941748033518024656769960949766932805596020547412795676038953226284020071826627265235105051687143034199867919315223663307430010603636420361027360928980336339410832267518253602739512191833753961101580592598507118221989628744144006825802918649444141519064156370999234002)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1882543290307995024407095471592227789839459106771170613489884031442468142755985367,2386981746467566628293896157144,36750256177261958510554,19554471359160032998530196309653467,334985658634503497718150761527189813212,38944613459446694974918353094293469,63215610879031321687857538914644968175747656628190,4660951429520616889939730435454974898981512759145177907145935233637219344637412092895893842746305992856811501,10304662483201372620676716714047472,1034939117892488252207729138822290988641127132913483725709095679956273464168924011734503634937,1034939117892347432743622446420397170968272420932101520135940544624696339276909288245950527487]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 250760325407485414293026696146838056081622556929514501696795578494246735637897588483417524141735989847527018105728512169681641337449752806999421857904862172946640405853300823539728775325453545470828318933331839507069723534327670172280784687687146054604204435235295402365741869871139637612625252790450221132027706496036658626261511257350015737379583532238290085357512710373963270690673378026942234125321524753610302359949644333944609268080601268953845871536481724377135354851155022618491611946492510826523373645403108820200482717766258438540563259767561445745406614405138374813920879531783365498188972003902023459423259165433051427246671389909946331737479371196742826963630149638071130491945934195542293745058155174614572000127029147737567395579755290036720718036429265765516060830104068943291213669212486479477540856866009360187289916821939051855166593738710098790027331668841938779181422534326956944855104497089453466348233769354221898736347936886411236633685564585788845985243642495862097338906173301922780576786404793978860659641195668569201565618869382975282609599378860423434388479579310535290677445632053327400955442196858903917846765575974925509851771259968143721779632566421852609786305047581440713985388100508744964353728451604762128716541714626170611026870036995037271845800712629473981254738245702144931826616660196445403827697788167749910749559661096624666673131345782466840723430333588561354001206343620995844351288080940248649159904355836910364888149010603198032830312144178896672142481588488429093453373557755613982271651078059899127668266008737166138075615101555179106962361581784187108037563395743751175934468972408565386158518082990197711779287784245193009161431845650181428731498389156749445850657544703041936826744732166342383140899363282433903160754471694471651159152497672035016996480802957910185655468837099896317184079554514224877936054542734120831298145797427782659396019694037520825344090848842104307747791154827136939119278151059131516383508222395886931014811697185909058524082481988398232781479646781453152743619301464432132897535584592780705505451607714025893429267561534994409666293891426219913429101536865676505959922658040998591607866545735246864163056159184270131579494759774270248004020295804900192482927167488008086036624587666949852789752272404099827339184819627387310598793501421003995455772437109003096008419252949028348050727464165158575915603626125713278304459021219499100430554794230564903621887344083474148945869364354123681141598489494759491449008759471737699914042998611607856595295419538255281308804867617306274491420229343371664557893903034986073757811396167374597215480970217192052038785353804466806054792478080155115968908424321407265883497937233262933563068257494334945293817355158089535767069111529341313941779494425538982753337846)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28052081000227866985593899599516462874343195063548760061155992828968548581]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 230 s20 14336 (Replay.Compact.unpack 230 14336 646466596979308821327265039576931167515210509760533441596568361022673785746626324619675846252987985174635666291112060940453226825705798806345714456608243075511736971890177081252874011859242321778873162843322441486789471528314919884039974468677020444863350350114088595855416096518913990289094863865750694163074337922042269776955936080952978634096127949465955787160245623725986748936561019797664683008849845489026870768868488240995893784353967850941294297706332906193034354302190770800455737922723856847558875412889559052502241669431996104443529588073254096922448925776738379450424298851475610646975823184491770493203686886731218499581021222549340789863737190032724974607085377465884443081371325515359150490417917935774800340303932303916582041260023420418068591685307955093791642788727287112734498208406202498701799368152990415523498544054451154601112679659570446726013391655512269878162228884653058817918468418133874303777968617784260104003550939104563133761409639959623368149499812922350520885560293042510829364698471982407707071226058009752699579254667561620741178632427467380326114642247441496316709895414367196591602798071907610719005424260480501266703244620283479869091020050118101157103218441022098952892519599739032769402878378569363335251381168566537639432934904523984484015894600292412984395822850505938976952838)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084469863702388714486389490411966658183269356806651641864 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14565
  rw [show get s21 14565 = 32566525313674753300084469863702388714486389490411966658183269356806651641864 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084469863702388714486389490411966658183269356806651641864)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b49 : f 49 = true)
    (b55 : f 55 = false)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084469863702388714486389490411966658183269356806651641864 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084469863702388714486389490411966658183269356806651641864 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=47 ∨ z.val=99 ∨ z.val=110 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b23,b49,b55,b56,b61,b63,b65,b76,b77,b86,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
    exact eq.mpr (j7.mpr trivial)
  have b9 : total t p u 9 = true := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b23 : total t p u 23 = true := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b55 : total t p u 55 = false := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b23 b49 b55 b56 b61 b63 b65 b76 b77 b86 b113 b125 b127
