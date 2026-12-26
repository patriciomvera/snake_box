import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 643768717489364360317315907589)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441483431939)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 648721082183211673325238550535) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 653673446877058981934644903940) (leaf 18143619719177)) (.fork (leaf 31338833059849) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 663578176264681548157429039108))) (.fork (.fork (leaf 4227341) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 9346855575561) (leaf 18143082831885))) (.fork (.fork (leaf 44531361898509) (leaf 79715733987341)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79720029102097)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 45631544647683) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (leaf 48933971894293))) (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 31339772583959) (leaf 4325655)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 18143619751945)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 31338296188937)) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85214231748619)) (.fork (leaf 85218258313243) (leaf 85216110796811))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 53328528793625)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 54428443107331) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4260135) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4227373)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 34637904994343)) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (.fork (leaf 96214716899367) (leaf 61027123585039)) (.fork (leaf 96211495673871) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4374831) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 98410250543155)) (.fork (leaf 63225878470707) (leaf 31339772813363))) (.fork (.fork (leaf 33538661834773) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))) (.fork (.fork (leaf 65424767508531) (leaf 34638307680295)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 100609542250535) (leaf 65424633159703)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528439902263) (leaf 4358455)) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 33538661785629) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 34638576148527) (leaf 34638307647519)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109234718)) (.fork (leaf 787387293610801321311109300254) (leaf 4358463))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420))))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4309317))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070))) (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 4391239))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4260169) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 61029271330891)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (leaf 62128917192781))) (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746)) (.fork (leaf 4391251) (leaf 51132995510293))) (.fork (.fork (leaf 64327672045589) (leaf 841863304062557166928214392852)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 53332555800661) (leaf 66528305946709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 53332555767885)))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 4227421) (leaf 4391261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332690001951))) (.fork (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)) (.fork (leaf 4260191) (.fork (leaf 4325727) (leaf 4391263))))) (.fork (.fork (.fork (leaf 70925010329693) (leaf 53332690051105)) (.fork (leaf 70925010329633) (leaf 70925010313305))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 64328209031237) (.fork (leaf 65427989127267) (leaf 57731273482279)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66527500755017) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 70926621089897) (leaf 67627415068771)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 69826572574827) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 70927023743087) (.fork (leaf 4358511) (leaf 62129856946281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (leaf 62129856913489))) (.fork (.fork (leaf 70926084186193) (leaf 70926084153425)) (.fork (leaf 70926084153393) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 24] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (leaf 65428660183123))) (.fork (.fork (leaf 65428660183091) (leaf 67627683438675)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4325749) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511223) (leaf 66528440279095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 65428660084791)) (.fork (leaf 65427854778423) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 4358519) (leaf 66528440393833)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 137997233119347) (leaf 137997233119339)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 137996964552795) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4358523) (leaf 4268551)) (.fork (leaf 69826975227967) (.fork (leaf 4235779) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4424069) (leaf 91818415939715)) (.fork (leaf 91818818592899) (leaf 109412615250051))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605442699177659059233914888) (leaf 114912455172233))) (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 79724190703633))) (.fork (.fork (leaf 97317584773263) (leaf 88520417992721)) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 114908697010193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 88] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4424085)) (.fork (leaf 4522389) (leaf 1005271995260933923337441165334))) (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4456855)) (.fork (leaf 4522391) (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 105014032031887) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489633) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 1044890913106887354177939357734)) (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007))) (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 101716168335497)) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835539113) (leaf 4473257)) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424109) (leaf 4555181)) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 105015105871919))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 106114751766673) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 102816619585587)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 101717107974323) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 100617327796279) (leaf 1084509830362486425114991837238)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 141303955857593) (leaf 105015911276699)) (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 138001260109979)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405495) (.fork (leaf 140200686117051) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 106115691421857) (.fork (leaf 141300197744829) (leaf 106115691389089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 141300197728417) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4522433)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 127008023060679) (leaf 127007083520135)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 119311441666247) (leaf 4587975)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 119310502125705) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 136904835801289) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 113813078204559)) (.fork (leaf 122609439662223) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 140203773386959) (leaf 114912858317001)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (leaf 133605092925651))) (.fork (.fork (leaf 121510599237781) (leaf 119311307415701)) (.fork (leaf 121510330277973) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 136905775325399) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4587993)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (leaf 140202699579551))) (.fork (.fork (leaf 140202699514015) (leaf 1183538385630951721292142985310)) (.fork (leaf 4587999) (.fork (leaf 4563499) (leaf 127008962797667)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4555237) (leaf 4588005))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 4424169) (leaf 138004616012003)) (.fork (leaf 138004750229731) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 130307497500845) (.fork (leaf 140203773485231) (leaf 140203773452495)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 1223157303181730225354450518126) (leaf 4588015))) (.fork (.fork (leaf 4530727) (leaf 135806129692899)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238016210762704572061983604852) (leaf 4522485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588021) (leaf 140204444672243)) (.fork (leaf 136905775538359) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 141304358969591) (leaf 141303956300021))) (.fork (.fork (leaf 136905775554777) (leaf 141303956283625)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4497955))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791547) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985967) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4432411) (.fork (leaf 141304358969537) (leaf 1089541)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 118209513185331)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 138548129792016) (leaf 10200743955))) (.fork (.fork (leaf 16912449555) (leaf 16912638076)) (.fork (leaf 138548666662936) (.fork (leaf 11274616867) (leaf 13825064995)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 24 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 61 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 109962437656616) (leaf 116559507521576))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 116559910174766) (.fork (leaf 138550143057966) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 116560447045686)) (.fork (leaf 138550679928886) (leaf 116561118134336))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13825065027) (.fork (leaf 16912449603) (leaf 16913031292)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (.fork (leaf 138552290541646) (leaf 138552693194836)) (.fork (leaf 138552827412566) (.fork (leaf 138553498501216) (leaf 138555109113976))))) (.fork (.fork (.fork (leaf 2236427) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2629643) (leaf 2891787)))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3514507) (.fork (leaf 19932512272) (leaf 24764350480)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2433043) (leaf 2629651))) (.fork (.fork (leaf 2891795) (leaf 3022867)) (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 23690805288) (.fork (leaf 24764547112) (leaf 25301418024)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩,⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 47 0 (by decide)),(endpointC h 8 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 23691001920)) (.fork (leaf 25301614656) (leaf 2236483))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2629699) (.fork (leaf 2728003) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3776707) (leaf 18322407502))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 18322456660) (leaf 21543682132)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 28523003988) (leaf 17517478012))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19128090748) (.fork (leaf 19933397116) (leaf 20201832572))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 23020404860)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 13 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 26107412604))) (.fork (.fork (leaf 26912718972) (leaf 27718025340)) (.fork (leaf 28523331708) (.fork (leaf 28791767164) (leaf 28925984892))))) (.fork (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812)))) (.fork (.fork (leaf 31073468540) (leaf 31476121724)) (.fork (leaf 31610339452) (.fork (leaf 33892040828) (leaf 34294694012)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 13 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 643768717489364360317315907589)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 648721082183211673325238550535) (leaf 4374791))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 653673446877058981934644903940) (leaf 18143619719177)) (.fork (leaf 31338833059849) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 663578176264681548157429039108))) (.fork (.fork (leaf 4227341) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 9346855575561) (leaf 18143082831885))) (.fork (.fork (leaf 44531361898509) (leaf 79715733987341)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79720029102097)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 45631544647683) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (leaf 48933971894293))) (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 31339772583959) (leaf 4325655)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 18143619751945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 31338296188937)) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 693273020434023940974270644232) (leaf 35737953378329)) (.fork (leaf 53332286906393) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019)))))) (.fork (.fork (.fork (.fork (leaf 85218258296859) (leaf 85214231748619)) (.fork (leaf 85218258313243) (leaf 85216110796811))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 53328528793625))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 54428443107331) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))))) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4260135) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 34637904994343)) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (.fork (leaf 96214716899367) (leaf 61027123585039)) (.fork (leaf 96211495673871) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4374831) (.fork (leaf 26941189365801) (leaf 35737416622125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 98410250543155)) (.fork (leaf 63225878470707) (leaf 31339772813363))) (.fork (.fork (leaf 33538661834773) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))) (.fork (.fork (leaf 65424767508531) (leaf 34638307680295)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 100609542250535) (leaf 65424633159703)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528439902263) (leaf 4358455)) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 33538661785629) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 34638576148527) (leaf 34638307647519)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109234718)) (.fork (leaf 787387293610801321311109300254) (leaf 4358463))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420))))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4309317))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070))) (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 4391239))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4260169) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 61029271330891)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (leaf 62128917192781))) (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746)) (.fork (leaf 4391251) (leaf 51132995510293))) (.fork (.fork (leaf 64327672045589) (leaf 841863304062557166928214392852)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 53332555800661) (leaf 66528305946709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 53332555767885)))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 4227421) (leaf 4391261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332690001951))) (.fork (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)) (.fork (leaf 4260191) (.fork (leaf 4325727) (leaf 4391263))))) (.fork (.fork (.fork (leaf 70925010329693) (leaf 53332690051105)) (.fork (leaf 70925010329633) (leaf 70925010313305))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 64328209031237) (.fork (leaf 65427989127267) (leaf 57731273482279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66527500755017) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 70926621089897) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 69826572574827) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 70927023743087) (.fork (leaf 4358511) (leaf 62129856946281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (leaf 62129856913489))) (.fork (.fork (leaf 70926084186193) (leaf 70926084153425)) (.fork (leaf 70926084153393) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))))) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (leaf 65428660183123))) (.fork (.fork (leaf 65428660183091) (leaf 67627683438675)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4325749) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511223) (leaf 66528440279095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 65428660084791)) (.fork (leaf 65427854778423) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 4358519) (leaf 66528440393833)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 137997233119347) (leaf 137997233119339)))))) (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 137996964552795) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4358523) (leaf 4268551)) (.fork (leaf 69826975227967) (.fork (leaf 4235779) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4424069) (leaf 91818415939715)) (.fork (leaf 91818818592899) (leaf 109412615250051))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605442699177659059233914888) (leaf 114912455172233))) (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 79724190703633))) (.fork (.fork (leaf 97317584773263) (leaf 88520417992721)) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 114908697010193)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4424085)) (.fork (leaf 4522389) (leaf 1005271995260933923337441165334))) (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4456855)) (.fork (leaf 4522391) (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 105014032031887) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097)))))) (.fork (.fork (.fork (.fork (leaf 4489633) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 1044890913106887354177939357734)) (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007))) (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 101716168335497)) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) (.fork (.fork (.fork (.fork (leaf 136904835539113) (leaf 4473257)) (.fork (leaf 4571561) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424109) (leaf 4555181)) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 105015105871919))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 106114751766673) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 102816619585587)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 101717107974323) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4555187) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 100617327796279) (leaf 1084509830362486425114991837238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 141303955857593) (leaf 105015911276699)) (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405495) (.fork (leaf 140200686117051) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 106115691421857) (.fork (leaf 141300197744829) (leaf 106115691389089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141300197744801) (leaf 106115557171361)) (.fork (leaf 141300197728417) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4522433)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 119311307448517) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 127008023060679) (leaf 127007083520135)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 119311441666247) (leaf 4587975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 119310502125705) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 136904835801289) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 113813078204559)) (.fork (leaf 122609439662223) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 140203773386959) (leaf 114912858317001)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (leaf 133605092925651))) (.fork (.fork (leaf 121510599237781) (leaf 119311307415701)) (.fork (leaf 121510330277973) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 136905641107669)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 136905775325399) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4587993)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (leaf 140202699579551))) (.fork (.fork (leaf 140202699514015) (leaf 1183538385630951721292142985310)) (.fork (leaf 4587999) (.fork (leaf 4563499) (leaf 127008962797667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4555237) (leaf 4588005))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)))))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 4424169) (leaf 138004616012003)) (.fork (leaf 138004750229731) (leaf 131407411962027))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 130307497500845) (.fork (leaf 140203773485231) (leaf 140203773452495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 1223157303181730225354450518126) (leaf 4588015))) (.fork (.fork (leaf 4530727) (leaf 135806129692899)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238016210762704572061983604852) (leaf 4522485)))))) (.fork (.fork (.fork (.fork (leaf 4588021) (leaf 140204444672243)) (.fork (leaf 136905775538359) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 141304358969591) (leaf 141303956300021))) (.fork (.fork (leaf 136905775554777) (leaf 141303956283625)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4497955))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791547) (leaf 140204578660475))))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985967) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4432411) (.fork (leaf 141304358969537) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 118209513185331)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 138548129792016) (leaf 10200743955))) (.fork (.fork (leaf 16912449555) (leaf 16912638076)) (.fork (leaf 138548666662936) (.fork (leaf 11274616867) (leaf 13825064995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 109962437656616) (leaf 116559507521576))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 116559910174766) (.fork (leaf 138550143057966) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 116560447045686)) (.fork (leaf 138550679928886) (leaf 116561118134336))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13825065027) (.fork (leaf 16912449603) (leaf 16913031292)))))) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (.fork (leaf 138552290541646) (leaf 138552693194836)) (.fork (leaf 138552827412566) (.fork (leaf 138553498501216) (leaf 138555109113976))))) (.fork (.fork (.fork (leaf 2236427) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2629643) (leaf 2891787)))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3514507) (.fork (leaf 19932512272) (leaf 24764350480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2433043) (leaf 2629651))) (.fork (.fork (leaf 2891795) (leaf 3022867)) (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 23690805288) (.fork (leaf 24764547112) (leaf 25301418024)))))) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 23691001920)) (.fork (leaf 25301614656) (leaf 2236483))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2629699) (.fork (leaf 2728003) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3776707) (leaf 18322407502))) (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 18322456660) (leaf 21543682132))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 24764907604)) (.fork (leaf 28523003988) (leaf 17517478012))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19128090748) (.fork (leaf 19933397116) (leaf 20201832572))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (leaf 21544009852))) (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 22886187132) (leaf 23020404860)))))) (.fork (.fork (.fork (.fork (leaf 23691493500) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 26107412604))) (.fork (.fork (leaf 26912718972) (leaf 27718025340)) (.fork (leaf 28523331708) (.fork (leaf 28791767164) (leaf 28925984892))))) (.fork (.fork (.fork (leaf 29328638076) (leaf 29462855804)) (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812)))) (.fork (.fork (leaf 31073468540) (leaf 31476121724)) (.fork (leaf 31610339452) (.fork (leaf 33892040828) (leaf 34294694012))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,304679413863248780078780418,26611551472501694385986224773140489,186104251986542214890497141950568992778,186104251986539797038821883895200616459,22717804197570936019325552790081550,2795589178279578608743152335584827031729545696354209435666,43567507215594198805125342282715156,42512821916204311943080085215842325,19180040270022906191279623248289334568771031063,180786690887057399296261375476134842393,32886730854116157514563312765433374896712696565790,25151990491887668129870123727786016,13470597561010530488816491844017154292746227747,22717804196366732980586534314741800,281815159094122286975633414628268478508,40891873363221060489675871935041582,36348613619248819020206102291976242,204715716399240931661029344854877540404,13738239170499473369203402596375472641592135733,43567269502090665129625028923592759,186104251986542214742670987781759832121,196739373710084838569004015051107209274,244597423595527730689204753130610757692,180786691055414826934773596026428461117,180786691055414826935007800800579948607,22717804196366732980586532435136577,180786691055417244786286724495748370499,3169205089899514502266808700996,281811994949073091083036218040371122245,34400878286054996355003299541553224,140940972109,3644650234838908657026756776016,36601799290457907302482,159524073467490538805740492614337564755,3644650234838908665822849798230,24989711405599679413259709092335704,281811264772426257750606996552715341925,142013272166,3644632100508856551023087980649,142011240554,2341300877964058310528334680027441021751403,310731571538922934552498284,285803329829589708031888176537700601966,30506011840789780518678424959225969,3288099320137791868688260272242,3288099321908733349556975439987,3723878398533872701730916634742,2991094064391856910206391095416,3268289863133344097525284802681,304677643984648196863725691,10397551317006367000822953176407099044461141174114772586623,233962301564917945434128989302559871104,2206991148294064896001969964121238533673771585601999573126,39674790119581311752153971198857352,3169281252668872079474821173385,196739374274607258476056057037340283019,25962752021863400093065534578921614,212692057335377215059369014069516308624,24015492156778941549673108508283026,3624840776063483376198047174803,196739374185455023761037313553412001942,265862232723678548598829126245079847066,24015571433298488652639064568369308,196735561181581219780415100482062913693,34401264525765547754731697400451233,26936109646286007343011323707789476,186104252075671479867369263687937560744,43162096766047774152942870219264169,3644784425604849852068130197674,24989711368122979023220606944546988,186104251986539797038821883895201075373,2308641084901010426155525582032168899842222,751328401830199965595201289394025873053751355124289711,285804709201814690946484862032551547056,244597423605431251298635693903765213361,2341300877964058310528334680080217579884722,220668398865760987745790957904384790708,43242750948432238402841872903016630,180786690857339584946068513693184037047,29858083935000943687662457752916154,285803329997958015855437189731939979452,3149471794041146863022618120381,4199373111202938668743448072382,3723878398533908730527130325191,265862476172014914599720371986606067912,1505441481507866366797620023500,297767842154862020708585894520412967118,212690516010896621932307325074059301073,50624482917374825577117024631034283305277406995734014407348435,244597423605431250413191978365706735830,265862395022569459364472591800288678103,2911758290802637286683556647128,2341300877963929563555027474510490168103129,25962752089568706389893164498194653,754363580306989335672810803021516055676202065160179935,2341300878207387803441047987334787848638691,148459852004,25962682735907564155164629111148774,297767761025218769955777781656116531435,297767761025218770251015761027040022766,754354809512866131716417206616317990087034840102605040,180786691213871151963536491380830638321,25962603507745050016945417319125237,4991682551232965217129942749430,36348603640774365979220955191316730,34887794776707811614253449079099644,244597423595537402833829644264231375101,244597423605431251003163465779297947903,25962752089563983807211123655053569,41657524977320113908159717963498964063937754140935,3961659608259324773984574607626,285803329997958016003047179914728378635,42594189297145527381072347183255821,34401314102605517420796239815282960,32778869862935596765154592614650132,244587769029903480873579303445681705239,244597423605440923147914468705386664217,334986145461851585601670849906387718426,370210443416458358808805038768969879835,22068687921332918247504166001185052,423392657404706186734473563742598520967851430780797419247312568819585229918497,44542568424457712653901311507501347,196739374274643526250824648695112405286,200727545010123037155373195676716568871,41945152189828673927506035142103338,32941129103497330688016873319960877,4555904682500627811459051950384,2693952182760441666778899550515,4199313873395037688543783948598,364893531433318695317189810527848501561,92083524506270442819471640321910407802948239102269,24503042583965443603043527318376766,291121621541477460303176515840265359680,29856974723799453788243500499112257,2674044785497858175912212894018,24502874109260193320881697697501508,233962301564917944991317048545599983942,24502874146735860711267074377716039,754359194017756354329787078464950736952285780021285195,1481023850745307100354381416260042962178380,1101580559825538042718301262144090851154053824177017167,24015571422417713554258430401974610,26936099741556029352577140663914838,24487590375438877537865416716031616789038109015,92084773446028141190846690888552808509841895985499,277164483949227752419877727570321346908,265862475865002157194043504385235358046,754350425007888804793213646610518458368510330698928482,1644360053834124834132871930343372253204835,289791419692923541869961864077247123813,362235075679462368285721379428263399783,281815158995077412869076046160164295016,32453915510862602248077773164024170,4199373112531194322840518398317,41864280006663542030578308029223282,42837340469862738669863241236418933,43486615319706200879726026239840632,364228917673139742095077090018683916669,366887373664709573840884704139244605822,45110396607160740651623352146137472,45434994447018386152554990564086145,41944676733798531495709248820711810,41944914447302065171209562179834243,42269195287456958222492404841288068,42269433000960491897992718200410501,359576619450179031825574582286727123334,359576619687892536539913765307702710663,362235075441748863571382196407287812488,140938350985,42593713841115384949275560861864330,142011306379,142012092812,142013010317,142013206926,142014452111,42918232394773811676058716882440592,42918707850803954107855503203832209,143087669650,143085310355,143086883220,143085048213,143085179286,143086752151,143086817688,143087014297,43242988661935772078342186262139290,144159773083,144159052188,144158790045,144159576479,144160362912,147384996257,367551987424888527062997424648409190818,150606156195,150606221732,372868899408028190554612652889530569125,372868899645741695268951835910506156454,167493437809288859307717168816780906919,43567942984996317577863393238553000,167495384920639827629739691174061805993,41863963074673623860926996015354282,42269611266746657269405941041074603,167492788613715547790515867301322297772,43811946032154885476094455557788077,167498630502384936122017563281205629358,167500577851405883843980032747833790895,43812342201985809133755960339599792,19148456740462739700920832449974705,45110416416619516040888584421904818,19148456740462739700920826275926451,167501875925639862725580610421598851508,45435014256477161523720047385776565,45110495702818734796936891365200310,45435034065935641765066899723588023,34401264526974030852492955592593848,25963197756440607443559670334099897,32941129142182956915685006910558650,2363088258262086410022882507213735972114875,26936753373896771997326899487871420,37159692081219635016118158491750845,2931508511770125558515583160766,2931578632419250345192301826495,26936753365434291260024493385880000,2931520601028285667213412929985,37159692081219339868212979138924994,29857420399139886651724736125899203,26936753373896771997313700248064452,3169281252668908119266956415429,3169281252668872081673844429254,4437086614293784211702045217223,4437010451524426632295009489352,4437086614293820249297304687049,3723878398533908730527935631818,3723878398533872701730916667851,3723878398533908756916214698444,4952064843050818288247934423501,3723869935610413541557664485838,3723878398533908756920510714319,2614616411532981747643557482960,3644650234838872628229737812433,2674044787859293618926168248786,216680227991626147812073671582868935123,4516285764802221305012859179476,4516285765982939033117443494357,4516285765982939033116906623446,29856974740725743914825768683082199,3941811461496542637806823084504,3941850147122770305940413682137,3307889435804919377075756274138,3307908778618033211142551572955,3307908780684086572792720855516,4674732419752592854441660256733,2753282622960706511864854680030,3466384448673483194015612342751,3704068939906147500674024935904,216680227991626147811965585191812043233,2733473164185317259833700913634,4991683760158784831759117455843,4991683760158820860556136419812,4952064842608042356492755145189,2931567749578026538715247284710,2931509719957967308410813944295,3248480404358026903089242706408,3248480404358026903088705835497,216680227991626146631373964474400739818,3149471794041146863020470637035,3446574989898129970780940669420,3347527697054273456135469601261,4714380351965818014969986159086,4991675297235325671585865273839,4991683760158820886948710453744,4991683760158820886944415486449,4991683760158820886948711502322,5051104882929962842485103202803,4516285765982812925730270482932,4516285765982939033117445460469,4575694797429831507103957062134,4575714142308998702820923478519,4516266421989107470946063880696,215350837716757361801984392577199215097,3288099321908733349558586053114,4555885338949590164649665761787,4555904681762703998716461060604,4555904683533645479585176228349,215350837716757361802056450171237143038,4575714142308998702820921643519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 76668304353377235378936254043190734074778676053580436434686795475647923380450375849087104267182148694931086587428398917242239338948763758421339292164407634408790554727360755652104438745376120453928961630223566017720657562543411141704757532518438361958510509104752366909332397723809883860941002785898664686879456514684215719160940049192074675696518244266417920054080402163043187967035476452415986004045298011533090160646710304572102387041027404756077415528050241759406514584607898570908438632374923152201849557528336618719097695885392782959373368889626798858428308336624225024556257746608999185235151891168883582485520385190292435844901979238348967982127561581984164320406736403852174797090629200946832582861728505715490819471017643949708653529054085164371513077419486645624663507807949876070100536600108145744601320997774078788824556448072983732590343991184290650478547767091730207239702293506216037738682151726692176508308038618950632612291396659234495212157140219167178337561430201502647032435675839489366104153061338997630375311764669626789659581232197808101988226508399499052478391524254749284183122109927739776845360445806245204413843893964205077594612293362747437391488123642026394963044613422291703560512032132192791603537266205063726050394662898367993669265862088231175465036668559733474149636611332895405908923042210010683738932843684511330166531140981786500599595825736265276608908302185758560150332744084792147303550516467478238685011835514980917585513739824869747963149813872152921623277919462320400424723685788808059025697087874883942624005262946633969424144415061563122488208607121887329652180051299305411878286219098637832415441824254646763676766505280746776440095748369765320230859741191949808911068796037599567741601666732881026992277979730454941079053945854900140915995142759822114169666128423438751540396355963017530655649663242545152442604002440115245128960983358611363794960217433814165684522540812949408116926755444320354791141248388806748265061896235226797403614638493425679659290573886943103061456956727765135065810213234054663230141234232641151750077582180477474960563705197749859956544188337752561973089251660069143957129286285063650116748519794580546608599213989123950727072012692412503370707905092403787605885660268954730555999338639930068868135754260628335574925416802120651456459775122969237358395907669913512294554363438594057047811156449045207755968012089871888796458574811049386885290558936379219133439029986117683921703152441414287974894066869260649813439211624513217423569949150268648696306532273207593878622412175934772922797454801368026119458039880532298383422302441705410753658385716161677339422798276853300895716221640716874797054433415927633253119951033850648102543978845129350075260252985708144323664823026943968009984850648946790534349357571784463852364873458572717194010469444462397008829251175075974752376857495770491989987570568894655951388589582196882641976233733143576016811796483882771648235328174801983433592650031671775879993693763795690516726300598133598771122866643805127840469136374926680849199258969743477059877762888419923274437371243689017789369516680692794016335592427627440134525965375463283146923667821082965135396160135376553661043111493048574007547532712776663819387063859958054440251114584680937103260282720973748867525494925177906087518275233792789033920965849416339384519326214341228305594424248027954259131950706274455029440510290703146799199467652815821780497176149750950988172801099700413407645436723687005616070210248110611057058527875911374572656013782968790965581958376605812757107342897634351201272295015929005159833724971571619718881565128235402464307785597375600549632814271281021616703938963110072117949145343505375314153926863303528052724806888618403190052589778159323033251341371567751188093567935940712121866273535279944733422559540860885396613027806224615057086844290342588681002711288109661373067515037908922002338670028602412132353860332024620836127447092317165188405873318932636684962905409050130535560487068656645414152374023823931106727433745945820308302778344260498247409443654538042611367374264450275327674223376226845811858063718749503830054436787813088708896050758814613277942882296089813582926)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4575714142308998702819847901696,4575714142308980677426222141953,4199315081582879438439014732290,4199373110022220940639400628739,4199373111202938668743985861124,4892629212726920901417802076677,4120135278462438790265752261126,4833217762395335503453115126279,4120135278462438794663798772235,4437086614293820240499064181260,4437086614293820249297305211405,4437086614293820249295157203470,3169281252668908119269104423439,3644650234838908665829293298192,3644650234838908665829292249617,3307908780684086572791647113746,2674006099871630507778622296597,4734153542523806885168571945494,4555904683533591429792578015767,4555904683533645479586786841112,2931567749578026538715785073179,2931567748397308810611199840797,3248480404358026903089244672542,3248461060364195340917863092767,3248480404357900795702069695008,4496476307207441694694159094305,34400878289681773813847194585010724,24014927634359034497631122274652709,3723878398533854687332139700774,28559851265248772635984480359682599,25962603507745050016945417319617064,3644649025913053013600563106345,281816538684205374286563181400411247146,24015492156778941549673108507726379,24015571433298488742719854550979116,24015571433298488598595869039923758,29856974723800339592255804840251951,29856974723799454148540266781774385,3169272794910591342927906902578,29856974733472188871030606461702707,36348603640773775629365205426770484,34400789156790314666822143133880885,36348603640773628055414814773613110,4437085405367964597072870511159,4199373111055364716153771659832,24015403004544226530929624579445305,24015492193046716318264766279848506,34401264525766285732600836907078203,29858083935000943687647064321692220,29856964829951874786206165306413630,244597423605431251003163463579737821759,28559851265248772581947881634042432,40891863459698679883016460899717698,754350425007888804793213765458806858863089866888385091,1269232338501753784280145374108639786889889920920588868,30506011848043777960030395153748550,4549711394572603867728902718383357571207631432,35374939035030261663501614721929802,354244615838900883189965544579389297228,270518343732589668341019509247944036943,2896563935180329289225474785376220488995408,26368023871697582285618073192174161,2341300877963929563555027906908830953804370,265862394982955378107340423002442961491,220660853759855111717377115745044271701,134471353372573996202513605735724408152606538601047,36997412994933269703086823033672280,46824844568166357213403919544555607528715534186090805096064712416996233821,372202987712335879953086845153663128160,34238985495089327314007140776120929,36347989618887365047954577283879523,285803330275256584802972368094839116388,19983776327666737325173413738646118295877882476,36347989610424589072672802137444973,2945651667104091047748243394139368204407407,7239232804119049745371730425634590856876680098575943128531986326590072,265862395022569459364706811967606887035,19180949504507318879431666278502548461569086077,1481023850745307100354381416260042961982078,29856974723800339718400574065513088,37484418632984506334753980345160322,37321812696675042520708286523019910,50624703596732710265112618263796155238288601334319262392521357,36997244631460116396829827500610190,2983765290179405879533736452543422752723600,37321812696675042628810070742700690,5531221893601067047596593882825090231511880340,244591987919657472651178308204752179861,163707363415856724000925370810305104239307542401688,212690516020761455292052988652118086297,19983809010724697684683687476414479662195315357,36348613544294975356125141701792415,5051104882929962842476510155424,297767842768886324380384625457659941537,3961659608259324773984574411426,2989207810069971162606565849394205813510819,36348613619248818930129712503493286,3054542024518791347591533774021105310110376,2880193821469335973430541766318724724396713,2341280274929994897358997897899396608463532,3644650234838800511252675728047,26773880095735248403402004212552368,92084728773755022908915212091900692158203463340723,28559851380101300345954324523782836,92084862550995648721897836726678556756870822761141,92084773446030799646838260720298616123962456674999,233962301564917944105729211220783796921,28559851377683448706725066174370490,40891873370475058129219219137237692,26611393012549150474652209352282814,24443005257147421820573523649651928849778086591,32453598578867518377523693843092160,8141604095638547892120304075643675190909192072249525736134,3054542023950636290681429926095602449257160,26854563988681688700292493863916233,196734749390021057261558246488035037898,28559851265248772599960081387229901,305078271860710985750857675836208583374,26286993318060046824709804441834192,204715715834672574343773432228915319505,24015403003335005581424214561460947,8141586134879372922817173994998779313848241154857617167064,174443973988401363246565036099699655027577094983116954663274222298,3288099320875715681430851162843,43486476661956663344217073532375772,233962301564917944991317059540984763102,32453885830526723783090145503744736,34238985495089327422093531833012962,37159860451945310204367207345001188,754358464738950224799869058136356795891125082052760294,3010985880984756167358117976344336118190824,1341090720299871455868478214488672755377476238050759404,36997581374121130480728698708562670,372204042546194121397460360335843201776,32453905642403350847595833979310833,200237099066570288745782185322339774675094106641138,265862476172013705378482625205320028915,36348613619248819002193903611187959,29856974723799896564089489206973177,34401264547527393225536329593557754,36997412994932236667391094057833212,180786690887019922300633359198328099582,36997412994933269703086823031706367,24014927634359181999515117696553729,36348613619248819020208301852234498,36348613619248819020188510105637635,196210475538831934647383962920441103879534943507209,269408099156990343750078204944663368059641247310123786,3666789717468756055520180534594975302442822852179804280407148453794574,5268825141150053860269454463759,200728924837970407901520284693911999248,92084595072724352653277639775979696211215280640786,4575714142308980684023291908884,41378651200962255605622576806564629,41378651200962255191273814338540310,4991683760158820886940388954904,34887794776707664004217072038155033,21906101777553431281220981841138458,265862395022569459364706778965074809628,37321971167507623768772758745551645,341258444614200906683808091031364788934652587824747295,2931567749430452586125570872097,40891873370475058111207019651011363,268524501917174453772020434195156177701,285803329839493228493781202322612228902,1287191268524962315863497220416181926401927144965346088,36348603708474949747400941826478890,29856826164950110498593756398719787,16414829489969283978913743081716961676645405485,41378651200962255605637966211027766,24015571422418008684149211246236471,5051104882929818692104062997304,29856905399157254167244872430818105,212690516020829156466243086382749717306,36348613544294680244259755021210427,36997412993724048735567014504174397,233962301564946960096377471987784618814,233962301564917944548577176378059789119,6179746449874856632377844199900909518799882481691428524865,4516285765835455165716335203139,10544766676478624438165159962418319496776630366195948196676,25962752021863252519134941309997894,134470283546630348015702813886870229444198434116426,36348613544294532688325962169226060,2439425823195878592472441344927449115693904,29856974723799896564157659196330834,2858452309922845671490145923197958590894931,2931567749430542671314674815830,297767842768954025997386648549674226519,36348613619257083251634114519372633,2931567750906282192812317610844,36348613611995263976402144514282334,697754600885477211883748728502318361937412927596475701243161383776,116932263533857540553692416912386727294233739727717,341258444614200919313745958197302217302307576102359912,2896561276318610294322330200332875313779561,26449272401930183902095358774317930,1595459959802725429652189596414422045134519129371415404,3248480404358008888690196353902,200727545039799746109219751006428500848,6179674604279636614940588084365065518103939430009209230194,156864157617870762744337563727712850803,85178064500997042872472319033092063620190626613237173457097590,19148842992262549350840910433325945,99062616954,2814859607507293618933214021940750292456316,446096283949101959950209919,353583896776798888393265819896591225729,341261002643485115789302611318191775471798352944927618,1101591521132577405905500351510456731693201362649289605,4575694797429831498292830638983,1101589333251067489066889520813367703064002036593365896,11240795298959860601965833106436535297798706057,52093929536524157817741,2337505251030925999026462626704,28559851247114885305742838762869651,50623894319344840063404282119353595254617918167043626877457300,29856974723800044570495402229896085,26449272401930184010181749831209878,236968727547448260767086522290024252662352056466834517009813836699,34888101785837554388561591849423772,289791500574969112473386972039515607965,289791500535351403996074101564446774175,134472424053356800607020791140520260550672199455651,7258713083013303670230472422430194903333420135508447859622,180791640716103037802978328794078909352,233962301564917944400877120798183134121,24014917722375353907459193165091755,196739779407794512878607735618684883885,249905249059174629048298761330619093937,269408099157023010857464874322448136472502234062623667,3644641772358171363418626855861,3836087548218650282393803440915119821295817655,3307889435804919377075757355961,285803329829580036330057194135986017211,36347989618887069809970807240135613,29856826164950110480566163481203647,24015403000916416018380015402783681,121319087369427989526499044688662689905019254313923,4437085413632196007489959269316,110286520491388579649936419265660757062968585121737027255440333,289786957275600186021736869247859725263,110286520491382366929933045035138450415955378744888759055946705,25962752096817538851017280993006547,200727545634048443732645679314963469269,3644650234838908665820970750935,51227329934146511072095737753639636445397044492077889541215193,25962752096817538850997489246409691,206045106109543777319787973784808133597,24015403000916416018380011912565726,34401264537855839094671104567022560,3169205089899388377286107468770,180786690857339584946068513695331816419,19914371984280752450276400072592597764486571597561891083544396689228626163215282312169,24014917728420868575359661779751914,4199335634355046747838459712492,186112365584253715520954559344517845998,877110178063228910823677028420314276625794020487827351708916356083,877110178063228910823677028420314276625794020487827367102616015863,186112365584253710650491660146248520696,36348613544293647100473243922863098,506871652666041377594949934154736686617693551745575564811230778364,24016086405474498940258565040116734,134472423808343525672186717381100637300792832267263]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3945027424061436670337088634197242067325246384690689403754344551625559655884526690508361713924551695344929094492876452519966920022694812516486873292376387645593707308847575449982041093513925153737735462416553439203814181154121705120399187803472076065648370887206341728233391695124617878639297350103819017153703650294347185068638721178477449570907967930118208205672523540666352108143901849160179672485814584367971104454615367815226309665131806972639883410922210332816745574510990679330823541678723612015943937248685294819106619818994180712394212335717515986398223059142817520380158508820279456283031788827146460374734703257386567981333177726413352221919398432263222161749523566617050530749439275562452339337452842497753587417169919771499979524053993169622899036122100478317047551318716056985504650826886948606230496261329176044059717274756006344312637288480269912146441866833901412348022215296439115601611696591884662461663702592253126646783962952348350078966515038214946577499688040946510846067984444568678339464651476565814466126978359735775951882474829183214007650347593481569348845897948692988184187793275966614158808801766136564843643046261385212882628880241659147827112315121650525188112313239511525274171025582356365078965840977448453005452799210752727675218293332464857585410302292536986281082721181545206468500704949908172037091676584800323794478011375503954729997005123439153912077919450254151974587762577784128506843020467773899739554700242306686494822195629460674253893985033470301319032363679473604635901171762477662580988826720129128991778905923310013060797786690636989616650399844689135072265642302227653467376578374249814022439555563871551276594316515069304479545092958474756115485566308369502419445638218862492196851981478775576316011009206739954705954489199069323683501894318453514185121490988830248144045000659358878136842936961823040710354669769749720558974336448017310798538846704603786764877907589138859900835171796337951198082756645620429868957211172474784781785584928012311047718382930309860337178532708216849563057940703912167558849385653056725507167753469959581178119271445654886506349732476404826755276249623751939357754627619834341520983632562042109260775753587164450670040469079021674675693802082605375939128500871185454910362250733293077916351269013449521736690092410300463083206617650531672076608763942652239973715782057503705731635878081921974442491708721295695228315071083545374073427176353037945926297349248074022327642333276125737000569996928183527222340559644003731766786774441794830594434027306247811651372958320420862760689623436237188518945996182239854861911802007653038785076517223091754679890963048061527423622492334693728801399748881233751004298259217832212698200513451995824519783468447390351748861530478060782297325621288527144975788431404417471000888563378103559193038267434962285638952014785144942054550395589113939848516807450966778799583601303868493843738140998720748944618169700360073872648927230133250136760006087290263176531714998384119588233265065343467901685602602125357959493815511571930256923289000631866880810240574149490420336187656600120401433798274794159503473360395147064050811560923096011314381149585747892021937908905767192079321696896916283670245226922464512477041393445885819569829138178496204968648306688625521110758579068739475102241858576863135385146454905456801838832437817033239157898524075947686892430373493112459919613002977553145669890008957560858468240107269507503002452972998337085584069683375239210850649882766684018224506963936341104654436504525855562923300889042676239617781422903247992640924000781981132665390282722100879462006071789438526842229023778680807718535763292093687891396303242722849596873275653590759828585702297836658713899668687357263300211983091892482868147987587418418423632071869286348486434608094048020565625785239484122561900463517558301316879410354299899991273558369761731311214255625220993152032742155829872254727994134519631305549044621358390750924207372605306524364139177002306044131968222507169861630351171686112758)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015403015424706445376282910921728,754352617260279466268284834290062411266404088234775554,3723869935610413561348873786374,5068976845076986322774993786293846632558644252972099560697561722393612,37484418605178179447915184893924366,29856964829951874786206165037913106,24014927634359181999515119844037652,1524632498866206437547954952149249011487766,353584464694173729691511836379152716824,16415090826825700055800632573809323406120719385,25962752021862366931282223063634971,24015571422416532836517127920325662,353584464743682867896637870471059149855,168093117060717443690197038956795666505882535040032,34401432907372293315395946845312035,3723878398533908730527935534117,27098388727737259745465289083917351,24014917718748576448615305640973352,3644650234838872628229469377578,29856974723800044570455812294874155,196739779833647096794409754901029819437,24014927625896258540359344638301231,22068856289649154070303106226590771,206045106139284562441307294615890334773,25962752089563983933305310782460982,186104251956814728986137381747525162039,269408099157033899893044085076450046244453651451057211,186112365584253710650473645747202167870,37321961263987309521768161523143744,5715923407190782669520029395435310441926870443792576325955750838801482,37484418648699361344060452782937164,24503042582760059558288850816504909,92083256788441026918718136559600734171680938529872,289786957275600183955413381805773591634,4199373111202938668743444894803,85175122178402979966277920959755659419814730821667806757033046,25962742176372263093350481607529560,29856974740725743986942745207379033,186112365584253710650491638155479389278,24014927634358739277657348667315295,24014927634359919941346655232824416,4437086614293820233901189403745,354245183993957794326849152608494523491,180789044280397931634582743388680098917,1524632498866206396442411031896805045703784,372202663164052316589805480618274985066,40891804034951787901624815785350251,289791906767859638938543304787067802733,24014897915335315691232747059418223,4437085413632196022885269640304,22717804256813466701143979221193842,25962752079892577412450068075025523,4555904683533627465186666746998,305742318060122840006759277675078358136,163707095806951563424863613256766459896982276576379,36997412994933269685059215350305916,2983763293578430131783608064782922655077502,29856974733472189069193388112516223,32689002921395632641715080909346901385372881898038893614646134302807528578,29856826167367962137818616701555843,29856826167367962137818615895331972,351586159847331051444157930458828608645,281815159004973679185611375051235824774,30506011840789337598627078824825992,7185365533183142765304689907545254166848279199368771735622302692381835,353583896776796470836774495817057768589,212690515951494842859830994535776785550,289791500574969112473224703885473125520,6253336173601333798580968969486533119197025778808425125009,34401432944848993723449451261203602,206045106079863439670147300489048036499,87584989746502358205011343222704276196696526397458633279673494,265862476172014913714006429475520648344,1524632498866206408533735281398148818539674,180786691055417244786286724494137726107,25962128092829455029901055595910424,233962301564917944991317048532981880090,233962301257901561250849151631009781033,2703702151933648721566110946602,220660610242190476886619678899851105579,304679709011008799199696172,87584989746502358205011343222704276196696968795050632068470065,105262288946663110514090840460802215974750161441340379671893298,167502038204720104756529083238304879924,40891873370475058345429388673914165,414712146952585841143516878654532942672231369836054311681480824178,34401432943640510751799977752794484,25962752021862366931282220647486838,24014917728420573355390289171453305,29856964820279730161315023364265339,196739779833645886687998519554443842943,1524632498866206397653107738942510337824129,186112365584253710503440175699204248962,2931567749135250637747737105795,24015492194255199235868844431807876,1524632498866206408533440079418987611690374,12489789430711962898708359277387480957188314503,206045106109574001498440136028421133704,5110308364664699418077940553097,1524632498866206437548103048514997416826251,29856964829951874587979611712689549,30506011840789485334709255087101326,29857420400348812579478538015905167,341258444614206373135644478900970740532382366043313554,341261002554293024030921568975839101802558325117785491,22068687851210498055109441380160917,348927703786425697165992489281344607639,269408099156919562359302658182893868680965111221949848,40891804034951787901631408023180697,40891873363218994166102640828257690,59463573971944085122984016502550566586500746237570963831264668,12489789430711962799656231173298626938926568861,40891873363218994166107038874834334,34401264547528721481181629229077919,1269244030291975666557491694302178089672386945078531490,19180949483904284944765470248493539027223745956,30506011848043778122126993704916390,59463573971944085122984006532042207059047685209215465372620201,35537218121318102841946314344469931,26449272401929003310474641363015084,36348613544294975410161736666748334,26286993318060046896767398479762863,92083792115220801366359102228858259138560774772144,30505942510102213065038216379012530,41378651200961074599653096927499699,196739780002075849433127916062397175221,87588030217655070753096994788083910013857191719993383797265849,4991683760158820860555331114427,24015571418791378817263514471896508,34400957517844730800042557158233533,281812644075325390720066467934923658688,30506011840789780482614431218177474,9024291662490232695854643721978398610828715440780866491846,29856974723800044570442618959861191,3169272790188170816862733473225,212690516020814649356425727430185981386,1287211731688832716795495031873921153460197619800643019,2177923469780758495919401224712934495098318,25962603507745050016945417319388623,24442988900993688244147132648941820956691535312,134471621591342926819848712511496809427301692904913,265862394982954168886372903193915430356,34888101777375073651259213396514261,50624482917374825577117008678594443123362216453069227345974742,265862475835275876673440246468148991448,1197396607302843642783419493070795664877457201143748058,29856905399157844589160423312856539,24015403025097441221909818387502557,1677031144117885318240974816442495395468767,30505942510100885079679265815664096,354244615838900884223001227105633670625,1916619174419966268948043147960866589939171,25151990551133297450350774944732644,5620277838513471104152997434859958932336874981,5110366402697681060245363627494,29856974723799896546075090159703527,34401264547527393171484336630306280,35374939035030261663501588951111145,1101580558531969597292822901474625625909551850305492458,2003795266946496588838275863450103894021616,35537218121317955232211248051066354,28559851265248772599962280142050804,351586728002387962581041538487933834742,40891873363221060687869446086890999,25962128094038233131441306458691066,3248491284690277327364642051580,5051104882929962807292138591741,6969593825451598071268254446575373333363760927197910898564718038980095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 65818423450443118372900208310508645912207205681761837942407446313812881505860913169401247118571570741680427198263404016172511713184967767030134278572164887493856696638261725577860312634450964639678064785157056705117391934875234191411604291751485579383520458776911538854354608810142472497198169694691786448431134346119967708526379274511108951127479408550181932946393236747791693944637928239041171208305172775238171415097114293115714745491937417594879741561247771520894388047277176544441413582801748615705867507640153757378860177632907176091414638376219543141435292297313289914343448187564857482250628452250385327173240501471306981605718138346415884354656818453149816985522018134250971595440956570811900169728776212642123041110383453409959452194818953480925519634769385045682494009214801490887017337646183721454696578278388472155908578040071809174260650397968163657336885677075333645987137352364200291273541203437981953607071184080328867691474496185848378724762692451109152232733981244943427052782930186930792883298178676917895728863921353046880174491837908993218904594347572445438092214938005968859496769849351542042946183516196502113880336113380558118657482608421682480113636944080195229031208257145194937953907617449214099688815763226697468970233995005168496241189555103918517563502045441200609125937233023669327336412627323843145815648270441822562586894030050102130458921737817443694191996554246171830482647209542263253256802853895746771713431029174625506374702654845293351031101535686230605058518775796982132956780561980460631866359330519398268141448564333851982318593035857211345017275406327200606200200037787878287298384826752586424274495183990922802626189634401858544386361908430543726682624741464539930202823641194465164112073194081264467718886574164753167388457828888469149684000128412525820566258699639875513007563903075744194389859891214177101707280106788742024737458686913321733454925272362428475976167530545654903190092701436923390047118349726998761156855593049691939570932800827296731248478477907217406235428896999493105405350043907425734147877903727943353758331029902700221711311244030249541469404315785160964275014116411188957659650121684804530625513017168765219745931234550840511234065045730948211305838220955090726435066331200530803680271762335242924330105774374702291263650533104485579941217393729679479390251523597030855073852949837202337326143924999401892075552602046837879818823277074409322469738756526015225134958743770877858157869503744309627606371180111200928806680666607534196586724402596258182140480053429685456677443510681880520654686851942608622544779428492920012304025792798979817544703215322924160260017190763098366980503266427946895564844322167724994195060316861611932226885871944770148143003399525651421943456631854802544242639978784680996326960371497962281870331295270699508838091161823230647128740693959966508750201878376590622027769779593378678163419108090466289138461323629547428326882640673284183398923531664213237020110024061945205051797858046040480022819771077484173321207545728233434028092970742940160947403579519008261896531158097788445841717156519274346373322591921470240804027604438549050672054510641708673775509856727364801877405222025776558182763423461059187664039820525014537328338240512893081990123421254189409091132202579403938810643213623571978438877455648705207184403333116156879921763985856892729633722582692525930828464145596005156263559836352534725033120437380179227787758305860315634352283157297835549520415693125795574879635566)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30505942506474107620828778805761546,3005541365061370187397388296592048323958284,180786691055414826935007816193742738957,15701096787155582820706168320362609457326724625,36997581374121425610610668426499602,26936109651121710621469832621757973,36997581370494795833821169830860311,1524632498866206408533735263352963983480344,1524632498866206394024559392667546696291866,22068687892318255800852101250422299,265862476172035466043487901105787508255,6359095869060519456,4536115777825355249546074101281,19148456740462739592814643741038115,21905774882800077508576728058009126,32291636405231357677767748917237287,22392612161006119100650665973749288,21905457970150020451226353882207786,36835133924361464071286379633546795,2931588309728765365812755437100,3644641772357937108058887198253,4199325962653197797241613719086,4199373111055454801342875604527,3644650234838854561045811729968,4437086614293694133112160032305,4437010451524300507314308257330,4437086614293658086721343985203,24016086405474351366305971874010676,3169281252668745956693143197237,2931508511770089520916028692022,3644650234838854558846250686008,186112365584253710650491660146248914489,186112365584253710650491660145711650362,186112365584253710650491638155479094843,186112365584253705927692809721606313532,186112365584253710650437616950720075325,186112365584253710503440175699203462718,3644649025913052998207131883071,4991682551232749009157282829889,3723877189607836879129082041922,32453915507237153225034192329905731,5546268806876909395149768037956,5546266388730122256313482352198,5506652307472990087516710377031,5348137943378281918468561475144,28559851265248772473837299709253195,22068687852418981315028874801878605,36348603708474949819458535864702542,36348613619248818894087720539559504,34401264537855839076652308011030097,28559851265248772509870494774728274,2693952182761000181303219721811,29856974740725743968868964479964756,2931508511032147689380639905366,3723877189607998975727633208919,4199393669877974005338281743960,29856905399157844589160423312758362,3723869935315211555790528484956,29856964820279730161315023095764574,1524632498866206408533440133488571419203167,20446610168748161147707222080231008,20445897028229885302797323232220769,20445896999212123640973902074779234,20446847882251694805173343841293923,2439425821248381021139185121778139779208804,92084773527703884619599043608176150817565013055077,92084862730672714473234492934260305258058386118246,35374988619123491063346348387079785,2003795266946496588842850655980383863051882,265862476172011286936547585587996530283,22068687872975737888951016173573740,16414829489969284127477428128339126327112668782,754363580306989335007061059558211771195289048732014191,754354810092729078972239756392219911877909099294103152,19983776343622017019636671540078572498660529778,7258737057122080703489258609868433478887656885885727774324,16414992826172372935346372078371774988754130549,154935588196014866245134933362871067735582265742966,993848156205877428237179536917616913653569662451259000,134471354156624449348985499728125682831998405088889,163707363317855402327695093332853109212567240611450,41657524977319448158416254658033963592196535981692,13462195190891048582613142280467436236435774788967937742461,134471621232004077869323773377741300253318184113790,32886730854124797821054468377034102546341315057279,32886730854128785505061630166314469766647735490176,32886730854130114733037608041558843518106111940225,154937015416500935859068806712253161830527730718338,157130338340921962499440171194290743612240146372227,1287202963437332084736957993318950218541094544068843140,1101598103331327228727746741793955790030711895700280967,447606166683197760683615782468577704922341420401486074406953391756,6647326245212231310,27422946905149825990960751887619728,3644641772358171295239509677714,41863646123334841000422768004667027,45110396607160740651623356712457876,1372169386949346168217570119713749303432854,4199335635830786269336103491224,28559851247114885305709853414299290,110286520491388579650116088355395012551124474837227987726145179,6179773386811445075262088781458794800256097912710598891164,993845969037969559076463646693601009167681156938831517,1269252069309309763796052773776183699364047160143353502,814201472454037045340901836424670958691408456309642911,107068426675780922542468668416746737300568774969794954109490848,107068426675780922542468668416746737300568774969810347809150625,2430953611362396539340380868236401094297677196968004233141626540062892783187367588,233962301257901561250759077438902245030,212690516010896621932307325074059073191,233962301564937288689874613543615076008,26773880087272767395863820668868281,25962445012733657300747364502116030,29856905399157844589200000361731777,30506011840789337598651277476894403,890303139406834701552771751472047923181427151014498729300128601799,1524632498866206437548102472008059182028490,2896559281827520084878133608921308148602571,26611551490636024402067829469484748,244591987919674398055284646012853327565,1481023850745346749501718801246537436632785,1524632498866206437545889078891999907813076,212690515951490011878973037893922068184,330042799899376876561471194,25962682755250377395092883033855707,36997254534980430571779022460720860,304680153228277177519576797,304680743416115494377625310,249905248999746253608151284890203854559,244591987919657472651088220817162933984,304674839449082445487806177,212690516020814649356227553649929000676,212690516020814654078954333288272795365,304680743343917162851342054,2896563935017990779398043879188531699062503,2901987844824228598669608341387099362367208,304680153228400322821887722,304680153120190786462684907,304681628967930617632528110,37159692092101738279995128829875951,304683990151172052455134960,304667607748874417678489329,304674839377007259263833842,304684285695328028318897909,304684285803414419375789814,304678972456486086734386935,304683104599356929200232184,304683104815529711314015993,17841968310929617843360738850124920045288560378,2177974647817043542611947248798174491842300,2482867651986213768310643004801319013062398,2177974647330245900247975314054124210231039,303084430005717963307719608188052838144,2177974647817043542609733261086001481160449,2177974647817043542611947248771773325907714,12132977521493746355425041868187851863735146243,92084773527703884619529689950133077192996951594757,372204285786550513659723744197178955526,2515536753296194613051696908370048096540424,307072114052502294407260610101258884875,186112365584283939108644319103967041293,2482867649227617889283267777316972621338382,75439314703,34401264526974473574346326309705489,233962301564937288689946673336139388690,180786691213895330036846605238414874388,13202983128245516506623520665225158532456879894,4437010450491282843585693619991,4516285765540217175348414256921,128623384880410439914684062584815684098852620605211,24015403004543193477223899436586781,3169272794910591327533938546463,33752148201164298551842643976754978,116933333969616434252208668891460359412122296522531,227315350220280950139801021908056217381,4516285765835365080527230211879,29856974723798420806612965607773993,30505942508893287263437985714706219,4437085405367838472092169279277,29856974723800044570458016686970670,206045106109536523764924322608218085167,29856964829951874786137994779203378,244588336937369965121498335066463704883,29856905399157844462984860512327476,25962752021863252519119547878774582,29856905399157844463046434238011192,106868785482527006601833736274578884603132537069971810175489850,7171842790792201862012831629371263649084100383169727812306806271711035,9171381261204932511828412091348095080017296630266249025350,40891873370475058345429388405020487,40891873363218994112033057020745544,12849113144633727326005057152684118721196913062256237156169,81851808363671560590140411176162909301926620075850,2482867651986213768309608978326874747180875,51227329934149068833760071572769325316176123674322328413378381,388070944092969498205853518,17841968310929617843360738850233032837511386960,12489789430711962809539199748612207036950910801,1481023850745019897055898432343699773167442,231612009538004661801986616794490157679617733905640621841006792240218949687134,11062487351322253089309488979098320861083539295,1524632498866206397651336869530230776371041,2945653665084260771625838496511064713041763,48371428931206909947835445400636181253401347540560570922941456415235250024,167500578049527070769899166919892047721,20447006362761438534693826219874154,20447006377269433813784914374825835,20447006377268548370069376316348268,20447006377269433921871305431717741,20447006368806953184568901208774510,167500578049519816181963811017108920175,1370957236920567391484672589427423880770380828542113648,1372181352435643098929260732647992895870833,167501795112952788819752311604031919986,20447006377269286239832324698412915,167501876242591202540990276461815797620,54455238902939144787830,304686056654878271123756923,2373971310124390039708249346681830655825791,1341088530902253856863361170127118591141673927380899713,167501876123741705214676082296451635075,7387742877410799258897980057761588099917452480831362234665872500627332,50624482917374825577117013332839787276895869747377621529139077,24989711411647997950219589423765384,3397351538368912341695220849329203969511683073870749940665263640156041,25151990495518135063633940775212938,30506011840787713978833449515784075,40891873370475058327346811852461965,40567315194272303165123300609857422,1524632498866206397653402886821301411125135,12132547385307178685761299984929150615064680337,281815159173344406336611280158658566037,1372169388653326091840809323926851637647256,137757769721666795102184481534296085093143541815196,1677031148742631264828605648797723414402973,167499928735060728198413509519644825507,13756434334738458920286540386274510658540712426056661735335,186112365584253715520990592539583322024,186358230314045487888251528051170087942330695554985,92084728746519140058208949363149704057462892402602,2991094064390740015298436863918,16414829489969284058152785928357830932761712559,3308021213146493974739717396400,1372146788937464210956123212732578598000568,34400957528726243840259128787343291,307072114052502294405927399461793273789,36601943491407890388930,269408099023218550965043628104615929553909041688844227,20446471538803031875374264903571398,101247494501270727834039113004698589415879398615219157074024396,304674101200973144989669325,291120890849841525408581173294466275278,40891873363218994148061854039775183,36348603708474949729382141777057746,40891804034950016671893775145670611,62275715549400606483866444032154246845973866195437539482441685,618771587533811806979369358678448075233761963391172267041672959964,167500091311250207468509961512334661598,2341280274930123644332304671070783234545631,163707363415897930312183618446185167345543248517088,186112365584253710207769802377219282915,12489789430711962799656231173082454156812490724,9048371541767018566264413015225298697362662282830570166246,2297891166231496493352251135975,11240729937492586440175237724497829315684079595,1592493111791246718217807606871770631120832562083698668,281815159173344405156019659441247262701,93181970322149990116274818374239177958832337688561,34401264547526212615892416237639667,16458891953818143886143477998843833996336535545,87584989746502358205011343222704276196696821545363812632500220,42188184505795003966374198772865021,20446451717255293473909913005103102,13168797176677559532910840743127664858468172312464567932927]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 13793160527554802188202748811842655462673983455047215854383222929342912715068460629897746865345207458597470190411668445571790172807941195661104351851529500467067869742160384404458159860857277185943243644507013273546307164539752679443809851707532078602328981080611788746271301352238023531640899486409454496601196831109643255943152223698975596719542381844994793020240869377396280097527327958685859071282182494825814253176847954653212486735815936136480598729664043212188613007105636035519938184654107229799362117495692793293396322107002870084867384406607913369025106463691862203491627428478850350543349651923728220448828281368578017400393713290529601824390098432435879002425777618019681352076112873392418929079346404407863296180986070350975023966227036526067007632289125279673281407194503067512258508606556752091601126354719166850426865854295303883746251410945398260620976942036033972989323233631152274092898062306149935444676500271521465201376144104358132887533020710509335926661510320858960977620601892441420960335800801591732967508059124381638053650404779639347655768514918985339160716711385745353950166042590438947360854352164357794707109405400395903151391914895527791036815945453754229882356414397650422935320483221995057219677268459730098409746841419147477452848075975550772791102946033831509076417423887993913523152847167938475681043751358417939639962400987130130290014338901829805217424588775818563187548970187439772358998874327048810769533180458603124494254898038784422110483151188315340472717856638908684804125531839483096795095535638506375323038008156636384611550671596006150408550938003441224839400398224323476713906703913402581671427594338304727297941884457670746240552209107667232934557129559548231397780044345852957952562978282264338566478143902079915580375151140988133743326277903527571654998164037876630903010579545124872659392649526430510116376258539515323083953140409757526544682755076782002300461730715134283942811378791566249445087151041369218552313234987449162944830337156036899780359948067900724832410476863582069370971327757556949243198642207359184787583740913519260129916730223799744655295692604836656421113899939490084060902155944463347613570729853289335713886484710612418225645783173724396429508878542197596228122268532009060978731625421240436037944187063889318078146783851606265270267055978939151667719812113738931179255873780447928830524563681827394629917764516389447784462076350302722818357712340975581630405574426571955126281538048238089526002106016965066426102165569553329633732588835442431641075412372442028865649098951089730169281917090313566974731600219820590737466114744747620938210247778240557544180448442246883003237566565720531743138193253849177583808215273939328780513249113015624511106065295874890392089125525529126758782417367826161777190764740144000743584153666476168175927570419423314687703561289007712146142587684427450603336927065584493365519344037668811146182170387029024845766116658730651858970242599597100670508889504255618196674342820962227460181914437568177774481282885789877331967851442454725847631093607864042324314226650217071930404160204631004465679441454791577252735243035369668467411116625624713960686129171900204905560792977140741794910484694674000423657604417217574254401345945655342207037802963255209054769373018506684547448249709601987334327066723852804935137539932745041116841268935393950100027251857029739701396888945830883815866470156652592320403796290530137840558425795980221087212250524791129768478298820519331353165638077394789615390715013433992340850790046414061449757715412453152141153486213577605077705950151062666618443100199360787959579682299887696677009226511640074278487699141448604620584189062265819574051192998065539436852143734196186457014819024886677715902709162175859012845517742203701181301844340956078173451928265620789658857467830448744699255978136105329589294673309520170515143391125240750282595847590253598094629607619374719637318252611917499177558284051049110652375834717519620202653585094390949997864084050877530932545428254129792023845297325395991862014536674253224984707841119931946130146719556519001166178148909245028133986529125484599866968748719724826001)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3723878398533656491556548155397,754360657125297822575696347586929224933730646358595590,134470283181828375572295121454336536024563126409230,289791500822561956476607513468725762063,3320379818486956115983310429844088681526637950545379614725633153664709051115018269,20339651794435860019868413085127870869737445407,350923493178663382704348382329758357540,21986785683805287798545153555273765,3437807917633423879621280656129613355633301604733772661740564803065896,372204285954910357231648030507342895154,134831242885694185532366429172938651287578499717195,7549502557413825754196012407359303937154911717409645678198562391234640,304676168137035910117038162,167497332071614554076065851949775329365,250574082204308979417299089324589029462,1372152104875812453021110605523800820291675,34401264525765105032823350836500572,20446659697231835538518614219429981,40891804031323239267055699486218335,11240523041157468283663299280961934379961030757,169497016597655071893666098224668514407,16458891953818143886143477998843851590938499176,13045727517036719139707844584805412741384391044381335656556,46824844551710508048489259105912387789431898059434545869316443514297260142,1269189954731459762017644236573248623642522737280718960,11240697266397677963499835107559735097828087925,2515536753295996560780626887462794039793783,452361000612105543079850037871853463156836126682329054563385211332799755851897,269853729615853760216432979678230091898,11240697265729088385530793521557145443867039872,281816781587845704559879936404241193089,304683694895006758133307522,1524632498866206397653107756930520567683205,338973910638288843731310175021873174662,48371428931206909947835445400636181253401104171453576657209999486626306192,92082319999225747352020211658010611958431181740188,14273849068530325821264855533627818812467878049,281815158925743098524559968990955739298,957901795405933698454146741002852098035664963984890028,2177974647817023701716081918157463921662125,40891873363218994148061853771274414,87990549381404710765005387815752771066989573938485007232702640,941986672046693342957190542075915382397107,6179746449874856632369868507377897115024809135097334077620,890303139406834701552771800472708759796565889740442199474751051957,137396765127725884382987150896963015509404818544860,20447006362752287652493206621427968,353584464723875827563219733036420634882,180786690877116401986188172019386980612,22828731021445349401092404098084016935379269855701599403751554551232428542265477372170,9024147946091566040087064129946553873002416755017502988653,9024147946090807727622075473780297745745379743803032246653,5620305079049674589901042428745819210450803101,227990414402966518156106321199151538173935910072722409488777589094961639430558,212690515951475500046591039888205814175,9024291653721222958986164442392844743252966666101481281965,19428704787462882774180461885684423046907089572268360793612038454620886801953291606451,754345308815494169221678763998596295131466201246570932,27830982472679676107153300793778526821204318097487079159212895105043700200,1867704713119746936199442443160932537459761876422453769490697030617868586474904045,2371649977994112827796129834052381450564462335200175371196820132092604702213118463]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 38101512924639329237816302037680940748111213987936976147456029700145353845450001136937398657555236554390565573958225534862356036924837984077164239202311117134360660150876028703052705406101129197819926375210183430094195508542929928864617642164843021064215048940073224172436078932822455170421256856024225068808509966869320130361500458138610374924746537264363223567139177486063129555729545599624062862857707314960585781335382030621841107409513858423463785839732031891282354386943430429728715302195614734882704732790974120047564818523661164861148773155378654228838655781870554631960137391411334166477436321042351332039147380702280654844602411846138312764540583883511537208879468985798999292070029190752291269050903935466679101229941253601456107327903813472416313206763174187891270601451575305602857213955042782578207789155577651675144562039373287533473037016370353484046205545870542826304355094982599098240300147223077212661668332582205920383572428881938314980969131730257217300414348569917695575621173350479706195168015570468138071895318178709101237447730525366543180555064969767000599746669004788076081930549198293943589081926216162993813478909278581976732838588985056148634839595558356489691913166478343273640506361770158788190555715724276425439706665739096029267314541956454938726751327117715497480568305900209873046453971305368360106038584252785856097268998371447963754208302800689486708794529282378957197061131484480652905141364042526321809649032022540923022948765057066819890246411056798282037378266738831542552807963879740299849455907340338330296110743208431215610783634308435725848984700432157807337252060364875690283027641512944795767904190624306942193441010182222313794292854116567995077169013072429482671454934831818655756972802375636783074230539022192880904622121926680812343344511287495658794224023150922213341328101023052217164307807421640015541892447976563871292629603174812652769374816650510012149618538626676188559305627411919960061781837966623493344396733111564204559126239514317226487739833811439328097078446858634239106323472168217117050043825731940671849374356776030867421914758271172705656500318847856156008899460310398011722588423701473421282346212302202469101872993446534694848679384737740742556454464381220973940554093391228012020818056528286920203767850099612666999905991642425194970211984898623502339918546002526710406064248186431665915706412507273771953812177934081782222716978970040170935102021925290225035858243340886196880768074564455297222026858624866228590547834800812488263165270945071104228927544346853014645488620996040700304950436508535396401483873207154034684787590826941263863234224637906750616791056218734712638907727559927008793542684013734462369854807779182395781797455812055970328427118418332322568372750068806688266473874059673455830355369139898987977270205965823851340537310738044251363692481384582200721895442887653166677228363642743907906708162443438984247777372369141837391590731695929389526655087453515228690092272462411554167641391396327811482478030797684818051886696904425066727868)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1039013688625654723758302185797959096006391969798104323041287603213510772106652774331978980223,1039013688625654723757087100981923356705874924724984829705895147914597018184862439679014837120,3308021226281116189377641782145,750417173981546252431668192059725880910943390646138098834175630211,1532004240689142429413937126035525145068460379087680011305844209877387204912040839881832078215,5715923407191224127012849011952195775077135993583318587563041615649672,135287220540455560370602808497715431258120601649999575915953978303329389659330477323492240,3942717045871066879512718890276581299138310295817991275620290071758454057673497489,233962301564917944548577174166419577751,754338365389034051844714267680002418308222683898452894,30694478365452695750578505420792423932226797935520,92084594827709085418180446205922959923225939188648,27831103808900549891510001146396119224354734408180857464465365975584611243,3268295909090913988742438034360,45110396656728470197317215730113465,25963197755236404044468907309571002,3169281252668854067275066940347,13462195197103768765656462537029571405531867128196607941564,4516306319640423952865722375101,29856974723800044570442618154556350,29856974723800044444341828588968895,9991675825643501048601124411152698888053103552,3723869935167637605399876246465,303084429837355699227716789245562985410,34401264547526065005911029542263747,4991675296792387605841491696580,2009142084206316392351498779155743601957829,3723878398533656487157964774342,1481023850745505210664221135494759848352712,1372155428027060298278788465278287975816137,1372134160297542515095617588001449681361866,167499036239723198503296689067814034379,16414829489969284127477427242859373195942206413,11240517578030162189033256883366650669918100430,754363580306989335006087464240839288349332417561369551,4549891071638355204385110300131858758770990032,890303139406834711052844659001540209514590975728461650502876568530,419654286820486313430332111322678970355410197840164430358102514643,134472423808343525672186717381100619281996276276180,75533641056373511594161298666802743558808833403755159674723285,921570136403054901635255415353776506279674632604580816748855860182,1101580559825538052688241634982946502166177450197294040,1592405421380752873125748561815830251067470930804251610,877074821748107264572155536946849177501671614164053280177025817563,304671740017731697280588766,92085799378327206898660772506985697694961473821663,2009142086154061569830041111404025210837984,4549891071638355204385111628441567045143862241,3451287888556788292556801688589007682669010196930443460128321212128227,36224031551856576092675769817607366316847058720691598761213895829276957668,340174600707179566335193685842093850658861861447563450593677818867262473706469,8511600137221363497018059629536575116098964494457042329381422503258184766591370761605467412208630,35039759478555575203385534163223209581097063862855128241908685796439790124530657512804091411173802257405229788564078664457215]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1731534779190512854343216372203478860551678908198295129155446398003457169537498854552511951498050869728930887087120741406467553088615530846982048945637423860527558093775654751994696734758961496069452347127901059249196783869596971186272498592997753546557985198656856666136505771662691593730196897124322886675038810985028486230978927909235407050611000016216932264333644918313694361416075910407288331766136646055409615047272119710775990838592370002362143757878702301685636554797563813116579869147219710868371061550422511607521920315809828261347735325549063013811421775438398413890966215625550565803234920456613193434635893044360645957327597168181346788195341208941454347491454633655100791472961527865141892042634547553465816872504035079091829153066713139817666029734380331116000717230206826630065562071441855956153316735242573217150007537618788107176878105294561541533201505165680044949979079428827974901603891876884262330836015990821828441952467863821627630187004792642555944777422080313601741684594629409334684206494676228058537276064806295059052216494528177702077381341675362121951194105689004252919040507225458530084796311318346173812708135343415798608704950196220691072651230803579137540663298668296652109031033003036975932690453194653119938704741368463898011964897395211730667894850026585127571802585952389768740363694600598123305041151625092560832172721030795700284409444335948643004804625243735432054367893440468011330876954046017876472479890478803904267460542198047740902641238150798642597553738167776683108739576652457652909344046374903483250064311940074563283920917371437918156591102653770473000815415410475538307389374776526419502200751890606750616246334345248280763896887533566782148405677509554470010536341918130850819527448815945733495222313528031503019216810606745258984394758743417172079627180397124996694796736777884805638369630061631109632973324908280374110678557883123107976829018143474601874303828203914103400147513541934503867913039307516512381898361370916968818462003194408401765920015670026836485937968889109244924020539333301840860362905292626543916449534261953392752801128706784850846201937232559168143612330593105697460360501354060756646305724844295560335874899117144869787972214724678779513469445716543408701314820064209833479043384744017069141399173489534040804398692428759781595724569047186690799188203005811863007888108267278956043341020614903879654860468324177804918794846168565021233039128447908328696871914940401150000264623711551551224249946458306968603697267371408568966048923726654642205071425172506742556013257659792373466537570795678367584044088320928684839561210482755152483754550451810033921321896294139210810365451656276411577377072087529233693990824425770844663894540858464726570485201400084894908332535757395435698434122297416844347949391072534003083246275673497220638059412987148306209228642191591159653439363525822991341047751646874062972995353932796431220110852932226544594037872139365917662962286190343495553907198001508860165837182144211159214982044)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1867697474899543138256001889399990022123761964308835415017981591252487078427073577,167500578039616293506353412195017465021,126832725662311367646128796506582441004135122647092874719957903798167252597335094796065990,25800473008111846123168991139437767,204715715834671364975213941032007900374,41378651200960041708103350944767192,220665883638975654828929671084488695001,4421602403564946643394613509163346396650352665483734410188406399278300,186112366198342097279536065542036397279,26611719850481367213785215750380768,285804709508811731431063030512051756257,1053718575729995875105113833959558941624897860394654947,21294430418506025786934206514259845263562551551954648928951524,20446481443539504272839624808144103,1023782637246374174374468139226923248000985138565586154,341258444614200913996833975057638725687079334980984043,2896563935018070012396556569889821294664940,20446570511142031293219598322638067,227315350190570389196951915093632982262,36541956938209240966662420811063165305217582472439,180781498580257865092398186884493483261,35374384431847737260811980162899198,196746189768410486909114318232713731327,128626952999588363535025632936630347485101756390657,4179091248785506922568735678438516422838234640044428522001228705668370,1496454774608204509409674112781357067067398220521706487875535944916272,993845963730354090201080174089524756728756040135449963,1053711998972627876073664464152440909164230584576646508,1434198666395084603036118550455810944875205365072146887847567131329242547599213194740293016947,37484418605178179447921764779662710,285804709201811064169026018145027431799,4745500262564993654542781149774827584229254864043647053783988840111483,167501551535852520123448768366808538492,200727544861498903604052904536343158142,233962301564917944548541147568424263039,1372185340687458679909501791967379961814401,5308436808983341904229223505282,50624335767863306734774185807247300947433340549907778145361284,189999762744103641826122243552342881194195961355654,216848231326503671105206780312557711414461325361351992205434180598428995089963569267514760,167499523017553687471768715447384874378,10544838511112314267191227426947101565667147467668728487308,304679709011149557626019213,227991739699970469047195930276437036672779911332056849426348324315309950770583,50624482917374825577117021308207761986391107170219983211208088,27830942039346916796718252681552455155401423439546263291408931858330033562,167500901736077409064681137526066945436,16415090826825213277970149656391896107605073311,993840120935509539606160410601762940570832012904799649,92083792115232100210011083796616990550865181810083,11240795298959860601965833549194421863846911396,30923220837043389207888167699058742677631005142732888681345155329647812013,22068687872975442687037827812203952,28559851265248772635991076624145842,1287202963437326636231403270948787185835954454936427955,285804709479109633116561196507926568372,1108274403851622742297680205832207701979035499658292900691894089937088359786705191321028631991,285804709201811064316636008327815830968,17971762475311908381241202225198132944769597930856740050161022245504754843381611470267,233962301495612646489965377941788433852,21905626349338176376777806958403005,5051103673118555361937637219775,2727403084962364701915673881366354912489885886415628907795750871248656306146483657,2559090237319018148476127470807641683074506,3379507039685838438468707217497998063582964278226852689102290738264115395134594509,27684921669106388487935649525743600136871643541461607710907229755448111508091683315151,186112365584253710503224002913869241809,16414960158396883545060615944640194498276400595,6228353280430229548010373537948634637496832002826939568554638815010264,20156086553015955624746799123500866219098360166990496077238138417030796258854398172633,4475537111060676572721964150626342062082155623287108899433914646502874,36663600013810268202193022739620569511224959097976106096450075137488821724,27748455833808976500777612638625246,289791906777763158809924318839562706400,2608766836630899708342923866929583995637346894387911409245724759376355614055833062,183441009158096718842830062608825032167,414715764108186401787614953564734277780821679914116322004499308009,4199313873395037688543782936042,12358972013249248286339006447249670580376738556513280630254,3211666673355196745085684786210872366706302448,36348613611995264138558119378984434,7258737057121143919720489944642462745737675001162394508787,175074779436749341330384791492344670735524935363377018065782673037701388018185598645935604,2341268976410901087159471533793017685515765,35340931652372426518623500722359222349022852035837715168727840317075725822,17841968315581915828607944405396331147326660095]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5308240973952196624664143109055372722453690867249586783877320527559232541128583004835241815842904499215524084617365110070921323595626900614133182481636590207483786377750177338936875508564562184551356922992816298890848229714794316408664845969398748804857758454224878572052584723477126641488241214642096362873005584252619878201258899830405350131837761818138303071256777806470887852561392084537402757175290719717483122649742967625039758140214387146522174058876139154652935176413300119283462793051127559947824950186795265216470073340191706797167760428903832861074733293265146226731585924965019605012603709278939579516449033984357052027152298937598145844883543643699392188834279662464443404954400730336331848369145135729202637097831531736985615609951444636626461497870848106429734231813398519242604500935305947448411920490788665430491978478329220269594102438471393306704643355624099876535068629861327974412094198236027104682139791755229938548274360328825341538390307752352934836905564888856623555637813255425907220421186351312376283479920958802568428834577290607589998961132797839286068883760580080357984955969266679380669823498050244772619854956170248159875619783792423999699553643789593265101427444642488980319828079138748401247001353859370510822497972268265650008932415489427501330497439841694556028969913186154245101768893282671150853248411751712762702638777722395925497612586288238897045182806647408975871323994327431942757010856491981605197659270473797941979352796211490832846641348192329472635547035117958956118637527671614720679498523547815786464029541720276758015135819953882303341831309768006339182119278940849716985706088335062385317699571745107415515255099883283060265549281208479655169667258447069906980332202707900177880155150898300983206982292995763699417093813228940241162340599464986289216887860686256489900179759647028558100846841031405709736463494426116192987387006723690383964052005129784441114386313721345010014782757589071829444222857840514679256529324180559658461627240458767169566243408989947630273209508150497093448297248387182487412385477855637285574586915882839275766279006852727697320682541461039253467482813555434444560768571550438592271922146266899480170863665824094238423779927838572094652348343866699770538626997639728849810859309804126880676581303518665246964919362514574750048210405688617180474626309620566935402018962671732518907266517734333661769021659157113064175442001987454462928416452636559704495462216240985386440339934015610486590654844017101424540079330961300664742491208931082164486806469751740303008275407897280504007411125201708921018476301582883187308593595380816391382195127607170777340229855695476691005956673873202744044891169903327624418874995707570141594021997466958129589049670451596413559122662482577267470154214478866291932836578767083293984258956601144325853255555965054053838864093952376336218079072196367868395285808593866752654710814202900661326396206751678078701975462040269213943088545527021654207522558824266323803518811743976344955909496431259106143478495365033367078028001586957383235721164161379254643066954800136347234669759063491504650351754020213804035813875731568074972944356665874656)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [34014232583080550222812712390285434417471441739973202957039753156702084609,412537148755602022523005493499612879495799507320037576490020866041041880227331,707651731196545830311873435272664323013896943514337525484024667656,304671740017555762533670409,3347538578714815561094660201996,24015571418791378817272311907098125,1382948127951373643553947296583581988535430464559848975,285804709439495551859429021114890133009,27098388747080072859314760584732178,15300325954488187460706155999060033141723618400494267172921820131375494965647390449176,2983765290179128640206728925108150864846362,200728275761249002707384825279825780252,6179674599529399421802280532147655670729726334352127565341,233962301564917944548541147577282633246,290370052970161854091564477485846026588871671232437792,45435123210916654328207615800319522,40891804034950016725963358684749347,40891873370475058327414990164368932,4437086614293820216304707608103,4991682551232965148954047782442,6179746449874856632365214262033743581371514826703150915115,180786690857339584946068513693184007724,167499604176918381270671903249442283054,304671740017678920721669679,1867697474236894577861729779636043197426940512911151977913812439885204306842984002,50623943398118648619766433751685508776887655056103008203742794,15300377813058142139843634263204144972771446537838351806100588038422785132426269138534,6253336152407151277308417965016660785435019751083911978784,763346698291915808240063410836686163045946187195883302,28162522461252807481060169538597065040126148440578587561349456742397878178,230707384002582998884501569991541627718664899913596317488342817904395372568520,58752733979435133547250044259420081426494811766180522652755078771607936998,167500090439699311021559509900665331688,1889954889749159926861836861343768058464154328423743857579420582159224347111301097,551672582219512421536615419905108944519559444633192027974097545981578765955923640535368293588716833498422213236334591]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 28758279626542360109666719420632912599111594167962704023986553654751850309586251067520457168536381661547752087663291725687850935035687732373071522161258834070967787960655284993397089485203272534538690869282331950262770299561454718552405811889978258543481444734000184918323179427791683480145012307049696764303688152626994441914329897125846350389893993719825842165869710817934460656258297418110718037874687946885179751380815425109018463516727007090705708912763373258833823477051727672713201887109926139952594785714818332889331308032334053707828055249391910213581915178080597698460020241926296278887535459299545696049936861360337820044254979023382696034714217107166852427654524382417211840553226362909636047902289212248957779599147199495875187087057623354057894718369193678302256432732905933970764647532585744797816319962986618966328759327380005533366340011073142926479919646166511897278527402589681672616137954722407973124261161291669966406999280301177953634468808004539453336331382054043287260846932151070756426986256959680999646892034948414789678410426127234408739977623705832131115772803680555837436259894138417555345771617197355419254486914919680930574007356245513444361495246310479233449366292743657679479372481845335759205020562706133684420849582050558321771142873377092234250507833718124683943591916651398659258239839984346765510923334355677642191284990912888221223754795820175820349890577343506760152406044397745762956368216007228753599248158628830403326644496522910956026255620724282538072720671945388635543729555906819741311528538584382790331942403453352327802243739830842009320868515963872902328535160841233658904684571747611247556371034797108740945117320580297505318084562156822944860602571693718021906910309278876897655687032961179471023898882948183354251300853808684333079474501283558511223789692200053801745507099815407663380761696379160441549364355087640465742451118995424229936564264091453141388050078091746656769994107366872354066027555951207636351150885230417730328333439597223757592213847194362791814736724277883696451285176568413929242919388253793424404537791129130740736320301121763980324392378766147931260043728298846651516879135319581271201597148193145849100870410531597343354004461672073447054343875023740373864795846027787855134753222888095474409341678331961895790727456166278168978390964528662603707124153100360956360186130678796144990547687213275772136667054117250419767324141210396534692094310136132268017841696812306914767700846662917711533778850342156667054164858592125314289484355503030984551897309597615165654303397015671035117706163977438992870486284067658604386428386594838100821489303842916310861874758846593354900110129317563563722022164763381339467902084872614366241314375560930051996580308385018170748160701536469588815957371184797812747183611279844412302078281470786062552844566669128989679690901934257630814198222600873252538398521507116243458)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28162522461252807481018258055206581099274870628660224588403661181523435566,3437807917633399350702928134072417226303316586315918865605955793559613,1372133493330755384754370782726895832408134,16821936921565671188660885102152580739315399917574040781697770765687545096424573572628161126342729,126832725662311367645751327632351906415378932741975980634101997417950671988326399597453541,244591987771101040273813874835413442790,307072114052502293078086190882873549031,24015571433296865213048790492389608,6179599762970097319439617323649797391513372590372863353078,15482510456825118120852167568348857232050348460295995629548749416562144812916342366457,186112365584253711979215730389765628162,1524632498866206397653403066996072831525124,196746189847638649423342613835099185413,1524632498866206408533735587642929117176071,2439313503105884573268244596060278962462984,6277865082086979812051428603148015048307882202672296927506,417973296122733561428490798124326078522433736650595630026361892033377635410196,167502930660467731416352584273773502745,417977713240395504175070850970493130672104027591176106462010056575683657998621,6253336152041642041715795744820539701867100724397835821358,2744204509781633180505685506038160308183343,304686056871007072773873968,2341310183939242557876867318352200762368305,304682365342300566089933106,126832725662311367646020956720918101099968791662950930706002686167927823183394341201748378,2786688618749546001338475898277504688025243907279185734703543086439569796393705888,227990745848552489611119712532418496403291133170130627025666789259060036772350,371894766317679214361149372850962434794331825746830776481528704527677573427424708227950067607453197937718307735052799]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 692903692859199944685810701379482152780621002607307995674352023968627642122617113239871839683591357664755487906921251338062321006850948316457799650694172913505113436752863145167401676183509087440394698770535622044413748936073747192670875002040759649572954356320018584407344648854679574807221742069104022687317613709020971736610780771321653060335561096164545880661851181628880108815130837586554650859683700777204303723863843082419465666220652448932979174338669973854633056710896328124979185870177107476253419865200387097696619402443929399835559121612367160567726815969674014017977042652060001043139794392338680453859741757835498504620480172018241518289980151368068882796807876346811863583486659736973499681237321050433132678080778403099106071868367608549177805413962565741921819723461207983813517454878415013139781009729130002326327731741917631533439775133241373240619293413320765042516981335588094953189107116310928624949616943357963329727660994341535406717745245759554165345721378625933731319175743801742654742932405458257338967217143698877997867941413821915865083891642482274971980491791321872550813178437257333520807581462624027475128531950912073028369015947482397342050266635866880652262002804223723834448730802538271234546881477835807136752533242472751422099082318061809649031688406366584903767692377613745743580310463384114221995519608807446948126189218661865525306204145635056838594981419116171634253976136829679878832953869406764909644135512270960383660975705806627012634523837594189970279988502198020479200021115033917375373135771690447716093659275669833942837963061819050256252389807135908537167483974194763442125491504979633217319950722462850037708401352144549159193032673433689035765755231096191310120126470791296492689383840310774831851459326224690076064185482747253895555351790370534577298837332142195782563987572698007491466604445878935878282850038320510857408260184194914559286826601813487812707252451355113276285432608023233731778473335032970187172889263296444805441240128964995707598779523753292220610869231714052370266548442190522194167070611890659089965580449688872744231025732122786863251168081919089583774397136689105136400829285977297973336298322283190131525431311071125275476086813038015836994724493431165063409937837352742416750550724578727798195049866260210233768466891762349773120047108704032828383953395890468745699011333116708243767958329939776167384497968276768961833790137179765192642832592611946855799414000959638228121439370626923192593155515478807445678146788652651134784167367348023910421590267861365640712184359720737837072629066859884180331108983253934839589905259432050230345016763764643657985113609667435569604623916373009265769154064189221288852013226879143222490310794511547112928572058910084838768755225361445688150893315337871653824037349842091612038423861476688209205189568176670875617212184526864)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8511600137221363497023488377840667463326824003458101927424577952605835914751183880895943260873251,8511600137222699104134353889241012703037070010655906319809379245796079168218493771697371128799863,1434236462960651543122065828815327189610415894931229499982718786446873052730284048835642761852,1305107819728576909090526874998384921290281974173704830,126832725662311367646236636292045766407470016154733324426292589892573582595538356587832080,2776874275948872101691667942613315379471121,1372184008619549178019807972448682385908501,829405008343602647165151821175019751153956924132077670633160319951,8511600136226717024198484246852266863919372251388811644360691574001518212459269824997549374809087]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 964474937878899851557534342058158955532913955518237948738200495696418144228242511877680472462643362507239816125218261528669540968613397221337759927137132383755464578931371314535241383458314670836021469187586254567476419853910282809249115869847684184592755527025510336762371383057064523883530430831938204852989705928361323385101465105511497561093382554138432705113595044368737098327978286746340355849851125213944898798159374378113127763026825105403576807822708489653303362155742781722680958525445114846381758695730778987091567749940324620722082140145111427513892558333031036078883626238389460766676148055205798661343728512565734098869445598262595903080750790699103394991935357252821257559241866424086010167808988727400149395064789331913364627516540805769124257782072097965964584260272910256564605964981564738608585692994394418463807460929095895392945985662771920397861543860088946404540023718474130721640636799930938310857097867489473211123536010307135060684777438749121947850677459108378368161577200726249394233146959573869125530158467832350269075986005786358570131087003447706557174189956528591644410977819952005835550661271021763710830004067414121957273173225301487360221809488320053656823432933928601852319000370384142101605436616818779523950444863693945580449932428850238736593812704358919362682451932688421706418177310202717276762387740823147109684986899878014132121859304311674924009974812232675560742681306834088474795485285464693632230481154437245303971489680835836900724585728514134951082378941736614902930490078562550303974313954794036336721470374260740452433894645523707759997179238178901743371636769097629483720821108994452693729157081207149485181826441716835199874796481371238048696001940853455061247143699483219895696705208529991698106294129904338824937997579824166421351033330531752199225006100499620325678615539339803834021718567385088331273678419071605015514492129377767617841710713050323775294498723530572878426638733247987386033542063397800347300199334774203396503668937510705849891920417910675213988651606814391051743802583877259890526593166467268016181023555354251826771950321125932331444903587538804075240222578069469773333636532186807808939848298994784696444750668807213059316880777685119247727151580560803344183133009819672742347887215581414945511922387836617407480317234553209533230812042925403180465627291972250299507253798477585070618072438682738065612776043136365345078842554725300407360043625680877214347524448633475545336798928090696384336346152807790719186948703905487439837972826892041327039421882460936542539402077634037735358160930380713447627483157312825740698574303692668741457060989116618380505519886794369113833926324401122473088814158368342686794230736030868949878647935367907793)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6179623708945681300030533263828972727374345369837755704572,1889954889749159926863443799397009072427322687124986140483588595874054913210295620,1889954889749159926857819074874399697831361673883508970423106865369688490501055922,414692058363332428514558398475891050469423910290553566337679074746,1889954889749159926857819074874399697831361673883508970423106865621894469827798464,559053844811999992433926313530622021030159309849216050962975052075761249101161528333277937694883433338369807722849753,15434430400920216818423263450196555402396654936231419354910045484158495709323602355108673298023452332670371691754154562863967994345162587875713149021684523810124755136015274029281958536703]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 66185522722337341578848689775053897200322739524624035778273058391113838359882697284513867623373818115181574412117441590433476111907886375963979297345165494748316691886287432412140642364631709060657148755165738924969527317637426342897848253043407255417902735504729209072930334654779196185748446075802281431352416419748958974971911808931371728961782031465384781154272873128708988828354023930491742972177100244734376751356670900727659329380757899426285109367789902072027804075129441931548707606153437767268797075294445451271091629074375227501459295937527931994803303782412210702998167883786324010168284261647491572167941850109365816918451881863432296358910913767777382790485840295697366834501844440283273508768495838447454698466288403327196387904441435654061358926593224770775716567859311922227403186339864795555711745088835761952538024146408029880029000048922312052564109660099325741778643527686507608296471956655393956351299263444160233098115268445104247424222358624102746559404910646308050134522527693905287684112978826396575043546595999233765921592611919360048113494174142005268231140375436321697345289628909387570968963509078033567383771202483291468962737157116041231786959309509228923357881201171098623961506692899451161432330617633254645093129878931906069129191394238731918560906288895316517915826979989864552351693972015811302428230109309953258117454954429931351839932097726905453561596477431698756594170911240594430076774999747850523579578944765547315087452744397972084299367758983486287733378256361187783173508570021449829010445979629995108823741015616112659784107093141121948316095605754737361772646120406727203295496663975886151278595091832516802867575187900091630886517821731194482126603184895101446930468935468480953294592072456760912750591499030579979631415406127540012349042572855574237101952800302861985337251478347488744118293816040829050271774599146044001928757472994692159746151076708828675125334612684211208316767378616276198742107894923641377703457538220080542597987675988549453205523755634184700100703954424160018971290343608009960867353566896567774049588516415381226786971051139321634130363017335370278330944204288466092488939465460125103757712630247297303696874127549595983037805037573244506787024197690188367879137816219654879010006353582186279873345252974546516994984414534159078459829213756620698756502897292674421249758223940959439594264480246324385838692990875821699463393783215326197731279397583048866789270936820677882308692427497864126679591989973272123114432069429426699399067827084147831285772092555636627924980749843164495164873545046402008811461212314345878507843264387365461254271003746576477208823659875038140326417121834929718475677544167842398192919292803524412912025569440058135070364992799792)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [230707384002592873318750116183950371361741002596754549953736068354061352675077,1889954889749159926857819074874399697831361673883508970423108193859525370953443205,25963197756447100751516811624720263,1889954889749159926857819074874399697831361673883508970438825852827994036665165782,1889954889749159926857819074874399697831361673883508970437616927008379407490459639,17000220439307149093995730692442683796990252628181489522214717996982545254962551695357,12947480180239818345164125014489412124331745686209383704575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 142960791923190703963769110780035339067274481044283170234232710730145854833554818365438511006710354503507170031957403045114545646219058858682441811153299225593969174696556646783756544800263277943987489706213034739008431590940150354520403530654273715855652922242855749025245669375137373720162783855136926230013053918257181359815672172067344897662858760993142469029389326391254464752675557967285960531589298795436849325740810613880130333419395543984124826158031705545217859347243612749511051984330499506068051264677268960723183502597873801811872800781197490624155673807267511490973919045071047772962209152693920188053471652941728784883567979627129089914212112410459470356289899412197959102646136320835904847179039846103869389126359579160190258105428896788956464718713281914322250533004520184657587361520719054842241508899833717747485198332264463224175038533653560840172839585228756359241030139412355558050943962423199286197074426799922644134385769656314804235113698391355870996523496870695219008390705059189567103112212574639553932627019627677362360470211033281749937423553178353252316928474238252783914797992419882228208635087639415301025322721522852125823490419134694673195847498246904495833402012653874985583079278563949705313109613933530961172702649962827012023565447177625364138544843858520097911765921963707260389748204718823340576638463457935395187958315175898857235658473356679920198066378351813024985993279527110496162979252601257232964416246635196521965123031988160055169862960784530311581902170933297412860668130942777256519886252460599806885257708607419781248910958357950508159259965681855063671555528090148186798347145159023168120491971959260858265106186464625074885846380331056192297911793516873493480599244987833053458118619192093258056110437129546127206411437994233551066958627528617810465842875177148580155694277329586572087654492079524225338958806955422552349021590878492967792123458263102030993603412798011776764419083679760196810159571969508015889673681086172426831321111546373178114308866198312257596775291665589954969732523225515852274806803099428558505391803956141129965366420520547518796969943976131361497465631416486640510617823982054865660335898985558855731564239944300401770197696838601159343744101335965151827646814288060559198687427543450591065145903935282219680410173218902372103823610336925896856592710740794065817951850896411469191909434253802122854567639200762206939340202115021121201522909842133786803990837794672428566242310912540140613206391209984501823638754605237812938228545923901062354545165343932451392136574699059866862168764103613705471534184564923463170060889903875175724712672152328875202385569868624955025935964765992014373815667288822627831908884385895535252113027136939821107993)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1287211732447286754534100815122849225521768033678698521,29856826164950110480574959842732058,43812114436732844940918541103835163,28162522461252807480958388371384139326682115702085325918887192540657854492,2003750069219148959219023051684461569026077,1119553376611930238258924976790311678721527968246212638,167498630591542007573440535197550258207,28162522461252807480958388371384139326682115702085325918887192540657854496,571203816031194266741031496736881514559430856644326652092397311315233115164394231780759313364875881851021,754345674636945645123698025137962347345010823683025043,1372156094182620390882884566754749815629974,69727028324120393889286071379013856733054831334725374046854046634825518270261407858481871916151974147,50623281258256883425864522670696734421875868843985643545831694,69727028324120393889286071379013856733054831334725374046854046634825518270261407120558026187138509080,1039013688625654723756203677439660534080411074839189363338766625309221144992769601449591155002,15300051721724703611988498624864142852325308888289027450370454901097018256500245768584,126832725662316795731905692648363768539068935275730834444750214566583640010799631405525427,69727028324120393889286071375921550820712967801774339017915287203421492146325815160912506183001156066,754360657125297822577400456226092076143525715539306987,78083989466327791711248105107719167722179058694597163203353550759440521509648460002080588416083253324306805704184238885198724441680427851088551530713321848830962452461266352609468031655558868322079582719]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 599163517633696071616368544769322816932445615072001534572340625737439579538575217530261006458433876171913339215158254048353580949702196529154194003574851476257925275512952587582828826425265631902615789893628890604503208332401181262902327918090649003807819413150699963555652854961411290621585022518632013757229848779659436753064796940692870593058641883235854499495159289400080409545091734325831933824553140219515928221493518385155225121225395581884223137357911707505926089374342827265659985150568084363376550515238280688012319959598090192421082642646955713912472411226970486624845050064887520292557712809876535889399535103044174066390249863609023033289521016954365360260545600054663858091099983559562650661269745685072509182262813499671639189170359005861008530740199362945887160468387164844667621888143277657562800086927469548885245126852898965491795098019803726022038174234359742152713550686974405145149946438565211609455798237012599836771045654916073819010921230471723244330252077047690336005587450351170553958979570939806001809152857917589625988691388347679224537488244869713170927131573143700514482069853240778662747954879031277796648043054645046151686775416581526788368769915391266987893474345852067827114839960292270546735363306149507234977616611980217413750172280547158102458091312564058928743053949135985577060760532049407032525781787642499638829582876896357298756474598750648015471348078277582332109737376304618107270341698330236344769899744750697692858829282436272401432813249563504918116100261924253745834044735002845234020740364976916522136933140290277194751845860406244523000558030382077866609199874392337606174075635240946647367771934014680181734201766334418318716225492643580879635384609737575025743361669219872755061206090325526132564544554009833229808456272674878141785981053178678702363761383734596323891114870390065539216328357702308974788661790172626582362636120277109703754168077195314127241054851109962826638504458401238695428477439344184759500264615289223263311027389770003155944531399015760140520069615584788665472348672465611463206401105355897093482257313499532731874020502945025611822561809264269818235980578673403368711306403386362616293761735006562161017200021258638725663513947914235185245952399259952237049732389020337859016066104642917228988552177777411717545890923855938886472616768344053577959253969226217060491080290397240804837191411399891804759147378088916396804526232999040959208943285839109171622532995505565808758876302504560609803024717060150051040260560748635841168271813319681405435046527380807552653846475507098926775392618000320945552089434437988195777692033996129280957635784315834439723426632123337979396159765661243232451200693627482761904116900203034617342055486804654431978540080155642814455455331462344988621122927138260396427335640)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [571203816031182045022678977420587589526105424256207931120654016389054955268323005067207918075777541843574,126832725662316795731905705812400570396705565730161500570228975596166420921400765446204046,3437807917633399350712794206870038686951933429494878567049439194753679,3437807917633399350712794206870038686951933429494878567049439194753680,763346700789615604029105407740980433167706841993751193,1197396607302843642783419493070795664805340233478875803,244598397121478144435915899863557384860,110354614185081139104503247395295890863439317772958,1677031144685535290778904084764570642164384,1039013688625654723755872420604580939317783668021452044125759113628504215658896381205893196473,93181970126134718697918871439043455042137556724418,304667607892998409363434210,1889954889749159926860229923308491092500697740789681920522850947600718512840092388,15482510456825118120848878969935520352297747097169219130662585073579526706933167926016,58751844192593625726129781644914490053345875003341201721684530629056441091,163706025371144812163427921805731834622718864009990,571203816031169820815949354411929813616893581892334549262712357816531916652220565754281558748332323613566,79968132386497828328815935549355844782906699128163269931146786721167258289770322638261944020525682795360072870882,8220472484089442139619435672759465815344425548102484372440154073071614808867930894238197317280882675119565823]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 40446139439858358834563762078782553379160258062828481693239390530049614953619706744151909493335631723374684115721408123505428334072043447753369205984342564064229833872176461878725249167822684942919363268031114500784577175590793916622076714412286620845669770313344329692501140040599978656414371776484008828141973607092810065558001994802375757288134472097746557427956994026787332218622019106438052355068256079382284966599438913977900862639879541196845236038358124249478760149636505150414737449904090758609005699955336946996656402614121058457261306338797389716256839533121534608789753132024718123263390689927524775748377489442287893599856893940513168186266636058246429492566889818315978199705492859792481865988448735894652129962454627271374021450870551024893725928591784535273763237076494192349229959457119769671329772218338118560878928076583432719922431494486411570783833614340156357881653748496456212744836896209372096042570261271303672260195324896234780603661523408986348984183336277973251957285097856333434667723195476947775936547767763118315460324295872316055011008917660462744724386531628156681617975628614248709594645491822270580608633142829446931327233066619017531135516153609250507466659472916402449967443668334737872661076054361064326022550750188435588550243275007755805505593325334033510570552345708071275831136862715613341525662113777669614145325796822779142363890640607477002025003774276822730500369254626631236636345963104482584495572638328713174771619143725761204433344157999999760579368825957979601754616333385228972877618854592149743137707724338258923074845246451076974923655886420008045028302538910885577860931258331579064824388029773421503925719874278062406869869718786961509524772949490734692375333779690561224108547249765334162940371223154374892870183762431148554218524466575912095161702184837831391968964524658606275672478239339713291576787538628080326517604298694330263832785869290275477418300700289994818480595731833127249960200636631078618917458833215242262651004482218136876328159516841016163679561003903992602485393667919967359107274124694626430108590604322118560908033134787424503228107733250787022810867709549088327539695179537881333953035108690163522424143508519236871742261426430286541722072040808812515758017561623889015249439102771445093839996297829156092629602055947337208293546220848159496267837165442937806425227682327560365716923373807064224873650126757314942924664307500373694529396438594228160248240646013892449646263283487980986176943465391698971808032737334332423686688203535259671433824573185165546053027248572904196075943158903153000525969369505455651781965970760987702487118798455943585255311123477893000347005314043517498800595284860860221973801253782406229844908220367395961551339133219411568642758900531813907172957)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [278657405172797732057947887346247586354363768948546569037900915410057654709446,4152128008698785462276808687237191562702366871724564628436075768032683,126832725662311367646128816255047535924996479295456230972922985616102526699867608673529336,1341090721102698283014850451116781745346682107908894204,8411463513245992541738684650190067463708950881131489896270487675801590114332067840810208737734143]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18616902362438938455039366031320202887878460146745948379331485847928849351627203973311856815844360879827266432326623614421588791851552184174808504422727376508364180934087620006848943841775055413769952755550545187390816496591578420677285512262458334639403611435443678832573847795416221209075582813046729434385326844563763535996221133947944177016585133320913108121623304477958457066341923959878392703716288429878386488815526732162633947163997459074636063932050192256952544703428624647744436661484215108688530418512196396880531813701482632662931945918585864556898723040604719526563168022553877868130345532669619133047284746741087445808214367944897484455396411930113912376270273635157153150477249735362883227671672320486254437216931138028437402509999233988166308130289772795022830622343260252566988719421108636002036686404005215655701729123743301766185946846163382120016835106789148535321231120306575258214841446712882266498020778070949081996138172988119722426109393565934539006340617110542154476852570379964052630715234583201253835991400561949542717662222787748966674113630318095932785751145821902725115932971028006790866308560742323749162448689587103558205553705220082411724452897835293499953763900256018800747601383851909032980653330558424836078171483704473566999465264849736704124444278065807205622729836698077408422096942290169289127638920961808108112099961074649788530964088245627280907335049119988668721315206604906101534049775729623541521893372604443733031992710084444273395924252920380318588369270600056414342754918338497669722983332522288838249919092132250284180722384649460308976182327916494518120947251602124175978861876654293710255131719574866864551429455261882733482780566108160304029696874534324690452973298357894397252012674023149339021630772352816469002650869694354616385327286204478435844871037981235958970022928024551903664606416234222079389559467060664436517695067621658611951420351845997779027399446778367631444722211056883627178089067727489856606943580969516586617662084078867143108752924039402705290528252715100122315064456435295116327187367291529176954940976557365148488259513710924297222725614172460027207631543401878730164607582365220517406842416008446332934820609747411237719104531721460242505188560949750555537395920200128663288913712328391854073767732485324583191559534741391781769549308915718322198433215046124696517991458274918413531407716507331794469375797874157265700228935917975972609908996450920623506931771527037577713770865137222812898345277232273619822179864104569502395647724518396673001711523906993650481826812575846228169423445478194043756223740675631394774298037241781966509221500115360454204594875208372248133699233336728792999254709060740410679315893626793084614812)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [230707384002582998884305410560118541565026579686240459140351013524932602736206,29856826167367962137818615896125145,12282964470233858628495128805350888888595120925006970551519248327798362898566522702009088117681884,126832725662331269743060337426737027057727630972528839291368577043023457365454337949675295,126832725662311367646128796506582441004135488245547771720865088411928104887789648068325189,1039013688625817761735150176340297002366491101753036273205680076761046952751110965981821906771,1039013688625817766258610633542070643627001457471541257234983261786782300175651190254105374624,51227329928147410575766980613798996775584183587528933551419301,69727028324128351061068627965288194569318511139675049074863108787606548858497829949011658667202817984,173312929583767438556241238209353008620855057283028782338902927073746189361463996000419486341609829003588956967089977744385224703]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 286024243734457102114588993303762388031920615417042060423054272025507573053731007563611952415282313559474476435311585163608770287503154256088045404054426170217874393734840402667698110541228704594498608828689000532108096943033752211943756012772837702097544253692940604539690434627974562881963218220048449438978928817169954630406936369732989082032717466997601572870209775269442684559874029675888155943349642116321943931174959427440393877019016439506411701829028294204226417367670070275121529007132098186905187559208431696808633749885493299076156178211289412856842718971601880520856049943873738420018284379963238937917160419472297084676614965253045980355782740785832694286866256110278569772653240439403146058398725189427764965782264774937534194731920915715430055510555292048271246801036974879678204802094774262407093513873279425062805004662729989152658819711498846775075071682362361723076103466674352753863683574108376242504242866835525003009855914663169607062871566600021075055089218643975664293410473946117311388771633103708731937542860207918034985234022617172140427178301149850392031234677739916157580279744420072578851292737483670603803396478187088805764255676698939989089054381003962716825374096034889005558436712062560038699593225437250931875833145940350018701500510016272881829116176990208317229710202613071498936172136975259120667818373839832452288819873593268328451627612345059965160789952384350333069676219841629618205109887648327066110988175336774087407448821038738669732819445766817352274481605555864975571654817427866330563166028598463090153540332339754898570192243187660939875580795319598335363593525088343086663180515641545701520659264670573263222995995022347792449685466189509802269840348596721151627779461102247725953535324343417679683260158454869894379281424378403439910310550909696827858787707537241576914461011944192945798525588711873421311353051020507076599940245598571749548611821028112974717799793949261090413752529686376614395242680388182354931404127898104005926392935286951952703090732882720648313642847590904510233352942431110982711104248832922478633725806516487768847670661137391765781326843381422384960526587316691241659289740369380431500985852808209861546709231192947911055655726057671020114936765871082343254983049823860893252778140702834740054999439360480810374373235338056822227183601197334346754524838230846834480632526203296042141781781366480797172393105289274951763636237106363665428119233246874038259171875568965683779584487703826214479618438722323911239234160537262209263835863157042686809898933487576193951511781724732976266807199917513458804603517959876201630050805834797251479057307916218645523270707085825523650816250164258322174975612014068341631084306904389044379616178322541440)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [9879979054822834948838710541210508953409757531760588216509886744518648889333478601909904628363277,127330231031362205509898699465631550188364666784921112410454089988820671884768319568457758,15482510456825118120865331604807426880387632842474093227644664112783579992836085493895,38620203843303981070527944316530824,126832725662311367645751327632352249703359552760841316445595620483607181063695688217506017,1889954889749159926863443799397009073051808892216097055497633213967983538339950836,15482510456825118120865331604660298326440195399469991901002918744269140958049504178462,1889954889749456491217916761887495161451008433924712740854458827709203914678186325,1889954889749159926863443799411975946256564769715956780068511271062072265235607896,126832725662311367646236682373405107590752343643346337082698468169082254770818340612059488,1889954889749240811644579556769137825330312276879323643699078503129355085796192635,412537148876936590458966938113846780735038696713995659401396534143032742031744,1889954889749159926864850556797617717269059746130568892112558878523606599249015195,463026486867162094015331950802373732689451523040338910771255854344812845482479476017106487492674295670129865164927399,27098418457641015708441358163718568,149835186247773538183013431473689046753433097077572851696395396281714539226086666092720978819951997427,8587683140582062814742436098926904833391362852767296468150555625804430876891032675731679813947418025941643772,3950283343594718201597966093188840775912047105391506201295751635607206296169853439]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6424687162435397398415703257524988369252631465053816033561310752960587613106895685943922059650699288117940206246465419241540238829515605158783613306448607389637458268343094160827825119370620078996021235415617985066005984089998489439866330364620028615133001941015519645144124683198273980000558196812919601459587807808094839115806017419780980512299610176765801133461357687890260085261132426624774262776316348332541984457968819646868604666939012466103194604183943446156046633618638024576662011549042723383065478250349911097914532204912186132484501868810905123866399816854943638371663786438391910605228081689745237762196463551746656019730361046958386816574693191657949602894580513206811016784600964473241075070558288807298647876435947229259710589456282998791020065347735276255521538565352721651592893856055677475159764063475828597495061026121228750166246516114515878117406848338849594027256307088430722311078028955482760639048953326822657381707698470752763304533736843852171427033302938954945725863755532841934021109123714149398566618815666409148504695015213059966626727160429305352216547856208777079658884881840739127781873647806349978343158148390569075962368432932863480029384131042971896018846892586457667398328698152179269988717059571937771917567117152764062010742912374139604109430952108197374651548667634793060543470572898305000119533808738890455150402157447791327090649039062624403844105739312827099466395611126011337212290126555887866519161628382600393219261537051492634307807539372071942969895843697602797157294881285359644683286271412819478206636102991820575877220496698815268131792861428864473231530204243324729885878046614972224082200337457189399398824531444638624707422076107385146904559827481986123875808298711169740397554129282203335964588724984984168799798358250010912315746031865771061478978749916808127041241971050507238891811389157232832138604275233417218023521285290853785533608938530192853418718757365225222957207090800379071248817284216385250263419683511733783330979595513618580753744905376949934881246342573976231603072236221611371487579204346024818395189754172852949659771746363393219474410118186664437853583782675294503857122394593562639951980179501725704296042484151939508419095056127848665158540990867887447666235018098153786264168667633537780801981990456262288676078264597597375121916755216104508722482204688246667857315240425321619990288929826091279931407906259497841474927167191953339752076769072439624768017812373755055045399434288901565844236617142408709054083323369871773269345175960833589036295212651254339126408078482766944715377044813924446121987274040193433735426284006754321129130204866719560997686053329300441911324655336801711897481516885199897275669700432614796263374342276167148890243933126890275584169551928724946051481076272)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3532819535106934906902233116916293709626220159290852748709098639382039049828403981148761140737206342856075897711845023638471085400597573319445778203906298506125109041934864,58752733979435133547250044259509284407288934258746665525845672217631863423,903467175865404349890011455925199182610789076826495772533336748833,20353835758730432839445433631132417777940271012794006162137267497742279875313435751285915919230570215672071036002450830986400072948888575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 445785020160981196213710011228855587794608989615732695165555914896051905120996343866086935595216745896626247378295912171977164028457303400742218832557780548816595061575995708013735531774977017162312417608117760847545638803363337638422604914431069451348345230526131609648966816796957657149507593122685292761435497882573450812391955948569788110597364927009950808760099807121855389416011401681176744969394714309597518998216212846047247311525212523750018923874910924276452809950674592230882247339091792557639579759488704875927026488653263046600504692909497969553454999065727945896790848330033427445732873259903712762246910998575827675008911868465421455784390127729045862621535976047132676322573999600761641672703675633577722595870681296626491515278157691873698878706670340686880820320007326410739788609315916229329492322098659883469362165612337453928271978181833687999524581272084853233546586633819581334037157729781553680251395571130465859922728799288584360681437936406226732442917739399263192119843981258168988389287275830296519231466045853407685968655421194098806582999073251046630278171209029384329218209414637657349262252878324734473707590477733930977031991738129364621762010386079921154135555393273183648790805610811292125516401177124276114789313842948658416227337690922952260056608300898201085245466548992553163188431615274575117070646054508319353969885531121195987983696851758540464222028581663296326975278542368147768231856259094550910974352618479078962734018926431234165004410665720775055856901843757113318272476782939944774276766161966507559587133017037665113700002749653268701544532558334426903883910802697100067258975670876965725490352907919340687961866652674295317222083391100550895865308576898244913819779913778117081643077245227117856494698858725340760964996762869614860709627297164294071985474637806565039606535071976139556772341447323204070764839143398372086312972233813998714037934480483102948871607689048887229521132479074429945606555687946038499711289995843954371529254472820937775049881146471013380629213546086450298357335450996584822431803976482650789225279359022264666789139394760798814841462369343520293284384877002512724260079104812742597734649615356309925867619999169438616410638091117241043100105740381266075962940951075736351631140939947801694225196373873005769919476340621736393855842188378293582262327600842643117756129124526087095259041692021833714325450153168967300447010637350119552414693711168455588010671182736010431146768746282290954662423614490119579267453223708600223873679154648006642133370019311792778181616468510974312246074660213863648019639713985627266187064267418629668654202404797192863996420481086253936842019476497550359963168734017227024)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [230707384002582998884697729420407220002022066615717380379456942268315609445449,2744207168724462022501057543036111090824381,230707384002582998884697729418580209112766316525190938291357987209760001340885,230707384002619200588124604722594401176772360617019313282760098654497682863607,69727028324127854102104882931403480326746941398952073971948621358117913586402586614552344873222125055]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1928211016220915185988253737320162205283096127591797533289850511636418148138173572860629591445304363374482469481795576010569339767817762753805813393437108198004509760930527373303134817842765941995077316025667885180338779210741933816946886246871874809663504784275946271612564807119414276160942462857855056641493016968216187344601650915022934367804950703269007831543787179576273422101872742721007591260624719928597715821186721988523341743066560362947134249617444149395559723740771381670005459003969727549491039609323719886799567197194636675283364614574353044112514296043471823925548374751558916982893793834825420405126889515162753700995894901980597607965526749780960035554861264557324798609276645420768206149040561952706341584642620554094869519920042658619596458425664186464844143154811895813883036495026036695631104340851850324083751541207577529111224781295790287001200235705620206392791702726115551462835704532136031533145065907837844706735913054340322119663140220906977374578961340621200738883422783599844494749395232711420174621620346691258810311306499684860200233163151420378337381721548942267808532747300173619631637139618218419091738397195811495290818337082845236234812680641261711092013590500159640564136473658675442568566832467119072518003404254814120596968259675883695042135409789788271903029913368087169084443980340066275360900890961028138917950846601286299968962808899409082265532716610940096656635554745893687207704170929297426658760388635928036914283528961175639969035030535583961443697206522027205061490391477168627795813765811872449121153815984094014691343876120355864002422781500885148397042863146540288025679248455069932417048593681236481829778781689084850592767266629145646376029646146060003895315986579536855752799994379888189404541212483828255917754692234701095921781174668965461772826476769737708314231509875541519057308684006547335297194081923044775181132194043171980928813022483037335071465031598774704367124497814852345151687222626230447189891730086209856737233284894879065295810831199903732878533788334595278413357704039486194897762518933177969586628277329099055884095624985085514409204784951100425411566952708197130640033740341874754574890999938914302903301288449227946899479420690942246246866938179047373055698141037139013487644412797387003124096329773151006319327178559387643580627984552168275410854712210219391452300972176789935771687318019396383666313238293381313950281047591079529511104181255326487320318721403036918517919774706889355537253560483104112311271343443677878698268408396208522629386116814752961161230925027203215824774271040965727989405443756845597172205654656259306288881698455952230320755143579431635254032846031618677644198508025888291813742902322905615376044320647387024252)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28162522461252807481042203298166529432710731997703971959394215174489618087,1897368297448191128818671225713190012403542776157422030503913755331397932877461397,230707384002592872515207381610993139355973316962148124431949156994488234784748,15482510456825780728992394122482603578228825255360750356741638244671613970548441331711]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 12063409374589198985683537359278708580270843832867764927694444320581762549672809892177504862964784098034244066856646207031499048483646202429340208566095758913686641916589169164131347951217409517011568923690956008714075865147010381548446327207253436957812057742826481777421764359668423000478947857073916662396818940304815499563066249150303551416309521923927967884050274401584764200033559239644222885706928934953281218932050263012217467000615265227049972020131042702806265347802288899984381220058048611257241273923869982448903752983941356782220186484405423217275164235831277583027372537196474987143998399198882452320834067259311944484428282531355913139586353444120247416077491940715028481400357547040152736802963322548580948461517707039816010298589975259575980758035522379714598095757239409781238943003455018424305808505181726259871863249142712741011192107304720018446112945157897782867395536797879440863409097703522930264892058396605788688771591527004947440697715195704386450446091859555289479052299112178944934828431320049187580012439296272265869350706381439384911132903439271259076751180931273778026608122591178247134215266938276479548901217718785650594265293344091691540101784279095867779839057913544631661088477020581949947102277845368216310999956381766779915234070812404936067382500175865708921087563732377165834369210858305183636785870972205571377875204596479191290841548640425682843395747781920205249198714607845183600954920122680491859698122161216735984630869890618489467618896118197736634748008450737258646896858424144510421362669477769055300535321684757055834184027725972065551277726194858543879269070404132819321817090290141792254362586948975211300873297213354440071339951642257357548905596463943860459015046500342127907464257566051005859482329667907355854522523678072550549781965295315223705435397222266824330063624576329737539268769421266675029200473504395583419859068864388748451637714964183263163482001288635998663483034233860156502510908722750680659545172681433841384250958606571625463113841552363893888624762830833713071400362576087450748399559447529536949824506681591178050625746867286787387826709972528805009380749038855926104522793202579496145795299648341513442878720821388905694000062096734470610368788538928996227511152067115446000398882553595809631940161229802269731945631780166497283282365778117524283378287561089297151220194297574182678357007888958270601626345892909236075561660627007120184498882758972532253147982513672633567283691729456830662862325130362981112715944175698455273175510277289607535807906276877776185340809703175455390942055535602900606055614794803052334125653490388537646828162541455378218074240012778215305818481148845914746594261272472852543432769437437803520576551479797055843409427781877634226140)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28162522461254012758204026075560685956539711543230972220696903180433340481,28162522461252807480958388371384215554584685206248568472028762997432367174,1889954889749159926860029056052958718716254995528139195952444359564755138733259263]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 16735506107895257030096446803939397975126220668903604097502234181107814424918299111500871758556889385417935743204591282910388164778740821616211424368154426404519195291177597410190171552981568448048324650716899914028414304438929190001646571545215530209511403078824665775054626047313054883876817444227070867773544299476889462178794240288799957886172739617130387290691833535948973475907223659792189591099124171512742959055554499447050016756510047673674976207570227608753493642752637837579869541286596056325184079000967213672093454886016330629844145364139472777007509625190383629575889092063870991723756735001232969028366143217222906584730760525195262831526287088597463012384124660166536861863588946755247385900687140824910718343988602236756489393158253119230299104752143612903892288973417636695730338041440395984753202150970820629713910020150761454763067976684670300865558422828675132157430603527580388251894304366190170861632939085582826881756536957271858145492151577339337689071920566506650879985315010267172810364229573202723183861263489812914598596014834091380921600988068576006537436414723978726013005877254834843342898230418406879666115738102287791069114599843316237781429324224711204553370718688782841289203848229857597525322527081519366710649780363463275333693254387126229962882859346676966551523863570262791859210600517004112440715483892459918795783192037327117152410744008823462508452488423212646086035971389604522578867319435128916739601713082947328468187190517114205500842304083379841217959643645754663333243008779628155209736916260115603879742863797620599618771521276260274919210249783410980897144850498387743156927430176983339763874963971840390699049957073704250915243213557286083972771372624809525189040031851087296611374353733164586948967385103693222774156589320072826071002482879470049550228108285378928948885484685359211662840793843350446268892937791589889405869194378190150210803106151588331206011065461762290103698186498851764494601851951857401839428493301774915210089783793311501634345086931282772611411655099586360467792673986273939653547383062853149392710576416111362286466552361575747667744819957560258717741592918989143481721394676323774599577269508827636307200133185152158814205671997757345211869056323652375818189761507341138279626178527400465929635475767559197373147667510468481979922352984096769781750940462575732572263040924660660385297891810128934434100820998344465856668030726781482873192381681817802688868899213503684752691993220744603084667738944477823990353758349606318175323098649367107506317142232454889427992265825296591644639723839727047321499364791110187134426081699724840040143888503514703972755465849488584110602252942057449578017322574632983549629470058187031011911500587308308074119743671133)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3437807917633399350702928267991237250315513330839708862117149975624227,28162522461252807480994312813094306119254740045078905269639468411932228238,28162522461252807480958393121398379462835448252181397007540499406288698017,36348603708481443163462066356272091,36348603708474949729382136676793309,28162522461252807480988326502387798740901777752004099374390957712236198897,267799246199202840432654839121716169673672246988564246742667496954750093016063]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 38740141961748847905482690435417206068304919364488712357032772180741296870857555974267297592755800381226474684018030596125904613143207162920824929725108193548846748433168319884110855623933866324306247613351272460910064180248824591903751614244577215744682500609983723326401913813942290264874799454371773086101493962158600745843009382274817794150397792030503075490727899036741408573040889322377680895641225796060523153601699427946537534999794399289884072853989038096005272333681197813097868676874310820655988777069568845533888202669218427436334622405007810766110206629627453970063595581497743408373283821940369073367230674393261976469542853141712623521068521627601452061082915335323392717639207433182754203537532463689243135814377165721914873719950000156089249025158707523566474931404097046022715741571142740306605126707226927477132279516265710845402507299302123119657417325427619382544754605540024274848901671401101531822175770113618086565988028704664771011944954509468575066737602045864639338269565647742531327628170731358901519518257350219551799793888625454974707132002983865250829766980856218540097234771638898929088536230356921553474495780323056274064229534243459765270541888884328200933177579225994795574801473947047540293565192750646163595658663531675058734458081840719107329674044269057654444794474260715518677233292616650046705414084401145596098679827643018563508649743474338457388785628002683614014393850425827469149424079690223777896752438686876918714033061307242935624890910954172779431631889160251000811389753426487175885622597423062943137772411135503044999340869264796486277208206901190678665655900918371227005754468888513797689568892563711774030926142401637533164692879049384396575833336633678426994465840997932699463355642099862567227525000034748743776096635447382973287382200488802855025658674192724234258227100360533374679848146466040850469725377125808327508160492881061783978979286156182840440538559344438003755358538921711493624142910415683257613234170949605340702917659105323176016785809693939402890180851604449723771054748097981358548359812836542087780983494341710199190099388598713496219762885433714460371901504312113598024616371872549670163417196466877859815052211260489737072710961160946513509477104556692691759082797217507855915168766029906202359840601015992274454886588431630885527455105833235137284717252861607444792962560528392032911797702741951374241471863934717071921109296775937079653008091117035743781997788835024741446120002566774879504223410777261327382534283524094189834265036814245548301076951227583282862868899010367726369258572838073346809198733289874315056853062903181256115564142694650485178181098891614527683711773581861735227863945867067039687218991992413275464379050959036474787711868318383417533973253562101615683032609755392235576113206135005)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3437807917633399350702928847826950618021905304220181095455984986471439,3437807917633399350702928267991227945151625451914712636582909244980240,15543241092695581875567206501604681088689590067180298083634686980480003136618273815581,40891863459698679865019657262742694,22068687892321207279888501615803572,1043089252608919207439739433021448297279175874181721672586071883526411179503852297030559972589,3437807917633399350702928267991227945476153921184778490380360997780952,15543241092695582023866659829203701990066560227565952595429168090365635038155848662506,1043089252608919207440512428612294465368627409896592632041233560308916951251592944825386778107,1066244820084962703373799298264879852551588944202325755040581620687289162158087082323525727494767521316351]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 932135685085980839003251969729079427401638956401052739660424482403229082067056770053550899101452238777205135294123899799921828629026326336095918640494596246153342918417149705243234749640444517891835307696602607498489966133767818866236634483826035277067208244572474297222484263261491533064108329815210988017414989250313046588865148300283039223798984201091565193212496125661271143033458589161362793682137138004999133405458242583264990898314861768686136976203357160595187932171872909476720249964698089567398691882921883525556046301116409665915675341747346859565813198518025478735443065232308333051476948716891325250277501760758031779319056257275003775769864599964482666175454315267295400080925914090816021570638418584017172917222019232436641298310198571294595263477684996298307178718079964721349946626723248501960606293381007130234754168665987181580679429383914166727096011863223695847880799871052558252417196162511145975141877281797018687272523789924949861107739297020378631997863612372503465636588319851207717670391076507238332585721427904873218035933835461282811063848757684365365322733403543451235051699289178470210955033658635949978080546971018116809347082659106400582231472534714317819074822974316212160719605975645207586821775122934272927633049747565147731837695163818869474558603793443942083873831977066575424666473301289359701522578266055535875191024265905431984604507189154597801964600315379356752098308282758810218207201741680368358744792594096825419750985069907200270228255479496615012440755615865003536577670948366454815397429628879589553120498506327407037468439091169609425197483035792689691736970421468325444569004230805646936789476384201586455778082388533190122983207030204667149217754366894367816363375948986413652185220991825398841949035298765431365823262431075712266514573813031258370854690656391493365619456022028703331576573273803050235297239739667967708775210209481954788644893762520405458667320480213668587035298796671718930260729919194183014353233040254182961222126639142143786459322619874509636336052982858483689833131138083011786143155542837797622033369611625233850013271627491928627410767429045639369122288210479330427970571762134095937824083552050648711577244954803733460395196015542454651494629066129287873805946048809828924979004498469706201366528958029590876717338313319861077324689001515991634755629043983261801574736098274393441978863404346270280526417863774215000254786838296439578340154665876274485232050531582761575715986430562282023606525150201113022275196212438413639793207149433998178609141801220239298558972260285204567251087379203883430450595225751403069634279456642294564492108311287430388248440640717918281472259938583950712416720001699293740069687036687252886836586162430836533979920211149417320147194151489788294537938845)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28162522461257226634292544056111769871419229980557091630098606969543835645,8544987157372266147346345435311737368633891395881280429404861540534589732533989593585473495875583]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 16253062734540089425066143166321649945408144776580628179669359838780965386492301216027354238579034654766602736149674406738291089758208571364497623888655720174179038173664614146177078213145522168071714431590061143806332282105364396087789429471090214549369166066891984112391459127227448976465138268583686116304996851278214270974625948982105437718681257675832226996423049584485176947412209995939307224882413163968329785458525487503771153851465951259589209548094314771016372643243007828177619411862652063018029009413413282244781107886106677517337814855991867101700120953460427944135555914558431245722477762938839468692790058587930067564943835504862709273954650340982189769477002257189741295284609734174304785587266222602226531131978550611372452671954856803222298939662307492956493657399113626662782624640394505330362076504187177298719128707308493031527526746704853158152058564462194234706642959241546972493400159219354330130522815894519610723027994651456349186345816112171611692382782083189032163522709579998187921565065902372525944986786177908257479556706107517659596900182312370135310072779352524157052899124931853600964192627911324231629803862545556633459141350214325055512619852772120160430997171950201170559080811631745138942504447177490228540930559596930136737548884290315781243953811439669919655284004009586593614791447779032697681607011057702718898764934216246124719512817575004577376027473427712179173410581324468253037118662688409249614175555435909950568125214265376022804192660514664764528650972763230151751352885629075294377807200210447850891901154132347847762522541962486855679006597027557758595503096808513153402546888204249020579407490187349799536511137748021719132633510349605842035486756464246379094377329936800731005439193492582272857781908076145831496796505011802619845158169494058692893460607026513938854417296503656568407435957653128654736768561847590544082992369737067108947211984486835278873210341734795624922107593159551972580808569056281938372658232535258861943446567186858861801179666691654906540761217039338722893920288290094547907286047825355485210660667541779940297295498670524468263093257262624006613079232557891999539561524991101652964342923350633335587859321729924171198338425691760668734059530858549331153675806805975603611744121841562757972079607708310396271804440728748513416284882608762001278400084720612753184725889900319322908299361717328960487515383096188302977756272616379846548110743228143698184919606511360858520509167118114080553504449492258112898857610743465993822416136748636029682446816943689110749772395726810691227187288049977130823103485929354716062452818882497303116020014831046746793184883062148314533059087711194631080719201763328008588448832684660)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [419654286820483319177603548338772942523391778798182650910076944417]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 34 s24 16384 (Replay.Compact.unpack 34 16384 15663310879094542009364588805741525404282781085240286309221272485753899377182962366609261784067723369409988964547399040464559756522594732598239414695847967341642816419109386979037)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 68751553227296011037101042473584375005504020730756520666409831706766474215432 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16417
  rw [show get s25 16417 = 68751553227296011037101042473584375005504020730756520666409831706766474215432 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 68751553227296011037101042473584375005504020730756520666409831706766474215432)
    (b1 : f 1 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b126 : f 126 = false)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 68751553227296011037101042473584375005504020730756520666409831706766474215432 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (68751553227296011037101042473584375005504020730756520666409831706766474215432 : Nat).testBit z.val → z.val=3 ∨ z.val=27 ∨ z.val=45 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=124 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=252 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b13,b22,b49,b56,b61,b62,b65,b76,b77,b86,b112,b113,b125,b126,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b126 : total t p u 126 = false := by
    have eq : total t p u 126 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b13 b22 b49 b56 b61 b62 b65 b76 b77 b86 b112 b113 b125 b126 b127
