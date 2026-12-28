import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(7,true,true),(1,true,true),(48,true,true),(0,true,true),(45,false,false),(54,true,false),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(7,true,false),(1,true,true),(48,true,true),(0,true,true),(45,false,false),(54,true,false),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738238467)) (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852274697)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110511187370117) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 86321394720901) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 87420906365063)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595979) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059360903) (leaf 127005338427527)))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1400875) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 65425170161715) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55530505150469) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 56630687899719)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 40136939708425) (.fork (leaf 99135754527527676485877828) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455598217) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132727140421) (leaf 59929625468997))) (.fork (leaf 59929625468941) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232104534031))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254343))) (.fork (leaf 65426781003847) (.fork (leaf 103367511405016791359471638) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164759))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))))) (.fork (.fork (.fork (leaf 103972048137830297449857048) (leaf 123709622509781)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144474900589715786290544798)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1892455) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442033838) (leaf 1974385))))) (.fork (.fork (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785076)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615731) (.fork (leaf 8255332459) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))) (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4366867) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4325697)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4260215) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681))) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 1138747) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 14227767307)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 1531923) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 16643981331) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1532067))) (.fork (leaf 13422362659) (.fork (leaf 13690830883) (leaf 14227767331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 1925155) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (leaf 117659019165736) (.fork (leaf 14698217512) (leaf 123156577386536)))))) (.fork (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 11543273516) (.fork (leaf 112161729380396) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 1990843)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1597555)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 97) (leaf 469803011)))) (.fork (.fork (leaf 1275109379) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 20341837570051)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (leaf 110511187435657) (.fork (leaf 118482109776551452418818180) (leaf 85221748859011)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 95117487743109) (leaf 112711552868493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 43432789794823)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 120295719893927177464438922) (.fork (leaf 79724190736521) (leaf 97316511015053))) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 97316510998665))))) (.fork (.fork (.fork (leaf 114910844559501) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 116008879808643) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 122109329903209914249134212) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 84023517438318590189256710) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 31337759301653) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 123318403314792081432674440) (leaf 1946378251)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 18144022454287) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 105014032031887) (leaf 87046200935750735069642768))) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 29140078338053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044227608610)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 127005875364007) (leaf 59926403915789))) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 33538661834773))) (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 1499191)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258007))) (.fork (leaf 34638307581975) (.fork (leaf 65425170161687) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 135802505322647)) (.fork (leaf 106115288719541) (.fork (leaf 96114251522628260181950494) (leaf 4362592305)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 12953575609) (leaf 12953559225))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 97926681115943860034904130) (.fork (leaf 125907571875973) (leaf 125908377182341))) (.fork (leaf 136617030286625992909299906) (.fork (leaf 1630279) (leaf 43435608825863)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 57730333745223) (leaf 48933166964745))) (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 48933166948361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57730333810761) (leaf 57730333745161)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 59929625501773) (leaf 130306155323589))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 52232238784583))))) (.fork (.fork (.fork (leaf 52232238784527) (leaf 52232104534087)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 140244250521373594172883144) (leaf 140244250521373594172850320)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 119311307415701) (leaf 134704470204565))) (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 103367511432038389123694614)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 138003407855771) (.fork (leaf 105181121531399715726983244) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 141302345441489) (leaf 145080544100153216969867424))) (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 7718396003) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 59930162520101))) (.fork (leaf 65427989127267) (.fork (leaf 108203214782563847118569510) (leaf 147498100659037338362216616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 68727329300533)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676557187077582258228) (leaf 113038991888536552793096246))) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 66528306077785) (.fork (leaf 136905775554793) (leaf 136905775554745))) (.fork (leaf 136905641238713) (.fork (leaf 152334099125940578825339096) (leaf 8523849851)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8523833451) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 16846250171) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4210967) (.fork (leaf 4260121) (leaf 4227361))))) (.fork (.fork (.fork (leaf 4292897) (.fork (leaf 4325665) (leaf 4227365))) (.fork (leaf 4276519) (.fork (leaf 4210995) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4309323) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4276567)) (.fork (leaf 4227421) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4456839) (.fork (leaf 4456849) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4506031) (leaf 4424117)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4489663) (leaf 4522433))) (.fork (leaf 4506061) (.fork (leaf 4506083) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4522493)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1532043))))) (.fork (.fork (.fork (leaf 1138755) (.fork (leaf 14362435670) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (leaf 1335315) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1204291))) (.fork (leaf 14228283476) (.fork (leaf 1204331) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 117657945423896) (.fork (leaf 11544059948) (leaf 13423108168)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 14228414548) (leaf 1794083))) (.fork (leaf 1335403) (.fork (leaf 95669054717996) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 13691740236) (leaf 14362828886))) (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 15772319828))) (.fork (leaf 14698594390) (.fork (leaf 16644792440) (leaf 1990763))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x35301534329a094c014d8793039340c98349b829300934389a0c4c044d8213001343f181f1bc0f18371a0b8d01c60ec6c1b180b1a198c098dc03183d1a0e8d03460d46c1518051a1c8c0c8df02460446802343e181e1b03860d8682c300c370e860686814341218021b0f060706818306837828300834381a0c0c040d8203000343fe81feb81fd06fd417ea03f41df5837d017d433e813ebf00fa0f7a83bd40de835eb057a017a873d033d7027a047a803d43ee81eeb03ba0dba82dd00dd7875d035d40aea19740975805d079d41ce80ceb869d029d404ea1c740c75811d021d400e83f6be0fb407b50dda82ed00ed61db40db502da0cdae09b401b50f5a83ad01ad61ab40ab5015a0e5af065a025a822d401683e6b079a039a86cd02cd7019a0e9a834d40a68126b009a0f1a838d018d7f0d1a051a808d43868186b021a041a800d07f5707ea03ea86f5417a807ab0eea06ea8175067578275007543daa0ed406d586b502b5405a839ab83350135411aa00d41f5583d501d5436a816abe03541d5506aa815506556095401550f2a072ae06541a55052a8095071560c540455042a002af0fca07ca81e543728172b01ca0eca8365016570cca04ca806543d281d2b034a0d4a82a500a57e1c940c95024a8225002561f140f15038a0d8ae0b1403150e8a834501456091401150f0a070af030a0d0a828540428382b060a020a8205000570ff207f281f9437c817cb01f20ef2837901797c33c813ca01e50f720772c0dc835ca0ae402e5c39c819ca04e504720072c3ec81eca07641b65e0b6403650eb28359015961964096500b20f32e0e6406650d328299009961c640c6502320432ff00320fd283e940f48374b05d201d287690369702d20cd28269403483d4b0752035286a902a9780a907294194a04a408a5802907c941e480e4b86c902c94064a1d240d2581490249402483c4be0e2406250d128289008961c240c2502120412e00241fc507e281f106f160bc403c50ee206e2f02e20ce28271403883d8b0762036286b102b1701620e62833140988118b00620fa283d101d17e1b440b4501a28751035160544194504a200a2e1e440e45032286910291602441c4506220222f0422002287e141f080f0b0dc205c280e10761706c202c2866141308030b0f42074281a106a17c1508050a1c8506420242c1108010a1f040f05c0e08360a0b0501820e82c1a080a0a09040105e1e040e05030286810281602041c0506020202e080400050ffc83fe01fe61bf80bf901fc0efcfe0df805f90cfc827e007e61ef80ef9037c0d7ce0af802f90e7c833e013e608f800f90fbc07bcf03bc0dbc82de406f03af306bc02bc865e025e700bc0f3c839e40cf034f3053c013c871e031e7c08f010f200790fdc07dcc0f7037720bb803b9c3b701b7205b90cdc04dcc03703d720eb806b9e1ab80ab9015c872e032e604b808b9005c0f9ce0f3807390d9c82ce00ce61d380d39029c049cfc02703c720e39031c0d1cc147004721c380c39c0870107200390fec07ecc0fb037b20bd803d9e1dd80dd902ec86760276601d81ed9076c036ce1ad80ad9016c87360336604d808d9006c0facf83d601d6436b20b5803598756035640ab032b38256005643cb20e58065986960296404b038b3c18b008b20859002c0fccc1f300f321b980b99c07303b320d9902cc0cccc133003321e980e99ff034c0d4c82a6405303933064c024c8226002670f8c078c81c6436301633018c0e8c8346014678246004643c320e18061986860286404303833830601064103200181fe983fa01fa437d017d3e03e81de906f4817a067a609e801e90f740774e06e81ae9057480ba073a60ce804e904740074f0fb407b481da436d016d301b40eb4835a015a70cb404b4805a43cd01cd303340d34829a009a7e1c680c690234821a001a61fa80fa903d40dd4e0ba803a90ed4836a016a619a809a900d40f54f0754035486aa4155005530e540654812a022a700540f9483ca40e50365305940194874a034a7c0a50125201290f140714c0c5034520a280229c38501852042904140014c3f901f9207c81bc9e0bc803c90ee483720172619c809c900e40f64e0ec806c90d6482b200b261cc80cc902640464fe00c81f4907a481d206d260b4803490ea406a4e0548194904a48052079260e4806490d240524f01240e24831240890109300240fc483e201e270dc405c480e243b101b1302c40cc4826200627c3d101d1206890d440544c051039120c880489c111001121f0907840384c3610161203081d09e0d08050904848042078260e0806090d040504e02081c09060481020202600081ff107f803f8fc37e017e203f10ef806f8c0be033e209f001f1c3de01de206f10d780578c05e039e20cf004f1e08f000f10fb883dc01dc61b700b7101b80eb8e0d7005710cb8825c005c61e700e7103380d38f829c009c438e20c700471821c001c43f601f6381ec06ec4176203b01db1836c016c433601363c03603d620eb103580d58c156005621cb00cb1c0960116200b10f980798c0e6036620b300331fe1d300d310298824c004c61e300e3103180d18e0a3002310e18830c010c6083000310fe807e8f03e80de882f4407a03ba306e802e886740274700e80f6883b440da035a305680168873403347c09a011a200d10fa807a8c0ea036a20b500351c3aa01aa205510ca804a8c02a03ca20e500651e1a500a5101288714031460450085100280fc8e0f9007910dc882e400e461d900d9102c80cc8fc132003221e9107480348c3520152202901c91c19200922089100480f88c1e200e221b100b11e03101d11068881440244601101e1107080308e1a100a1101088704030460410081100080ff0f83f801f8437c20be003e18778037840bc033c38278007843dc20ee006e186b802b8405c039c3c19c009c208e100700fb0c1ec00ec21b600b61c06c03ac20d6102b00cb0c12c002c21e600e61fc0cc034c20a6101300e30c18c008c208600061c3f401f4207a10dd005d0c07403b420da005a1e19a009a100d087a803a8606a01aa105500150e1ca00ca102508228002861f200f2103900d90f82c800c843a420d2005218248004843c401c43818806884144202201c2183080108410400043c3f801f8207c10de005e0c07803b820dc005c1c3380138201c10f600760c0d8035820ac002c1f873003304098208c000c187d003d040e80368382d000d043a820d4005418250005043c801c83c0c8034820a4101200e20c1880088208400041c3f001f0207810dc005c0c07003b020d800581f0cc004c0806043d001d0303400d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff10be483724161135c9842d82bac177539c98ff1836f41c0531c98bc582b2c175a08349764c390c1b522e309364ce4842e053ac9845982bc255933f0105d54cb263fe2284905628f1246e92170104b0835841c2e29d10fe982eac73a1374998f0826cc17661fb30fe9830cc1c66172b05d587f2c16d60ee304f188d843fc60e0306de8324c1226092305878207244930c1b06d34f1262e521f2906b38c7847d820db29424c28043fc60e0114c4830047d1217bd070185cac11561fd30619832cc19e20af106e88edc253131fe306de82d9c7d1327e1067882bc41ba22a889d44c7df412252a8990f8884247e12084105208ac4416e608e91444c38641c062089978082bca7e131ff10462891444722229105848eec4149209b106d8839044762081d07018c744179521098ff18ef444812099305f48df8416e61fd3068582eac1a0a09d904f1490263fe21fe31cb889bc43fa609b305b983bcc179608eb0584823a4103a1f850524825243efa0d9904898237418a521f193b88b3c472e237711378c7f8c2e160bab04928278c108a28e09678c7f8c13263b710fe983aac175609e304ec82274462137718fe98edc24ee32b111db8c7fc413660ef3058487e146e212d718716827945e6125718fc987c4a72e31ff1053582dac3fa60e330b8587ecc16121f8504924a9c63fe208ab0555830cc1c660cb30f9982bc419120c509838c319414ca089105818c204196927b1866c836e27763090107588cf4267633c91048948ec671621f83189883b8c5d620e030b9587f4c12e60ef31e884bac63fc6091304d1839ac10660daa9958c356c2eb60aeb05f582a1c110e30609c58c278c5c620c6b0520838cc6ba12f31919888e045a020beb04438261c5261233186ad85d6c15d60beb05438221c52630af506064c4c63f560c33045588d825c6309e304ce85eac10660a2a9518c37b413ca22c104768291c128e0aeb05f58361c2e8e17fb052682c741dba095493e8c918415553bd1844e82df460a133d18ff88904416113dd1862a8a4842e0535d1875982bc24ba308330bc54e7466b22351094e8c3bcc133131d18fe985caa43a30bab063587f4c1c6609b3075988b4255a32ee11df088b4663c20af09e68c390418820af11f508314271a30a9d064e8278c41a32da10b814fd4618aa098b1ba8c30cc11560b029da8c20045a020beb06f583a043fc20b51064d83a6c15d61feb05538351c4f812e518775827ac2f3526518575827ac100e09071cd0489463fa608b29e28c20c43fa21f429a28cac4416e524518ff182a4c1c0a305184f1823a417562f918fe982dca6f231f090bd28ff041ab52b9186218244a67230cd5049a48e46562209b29ec8cb68413c52d9184d882c226b231fe307718278c11ba0923074c83bcc13e61fd304198cc441cd628e09948c39241249229196488380a79231fd305354b2463fc6172b045587f4c18660a6b0fd58244c12460ee29b88c29241331271186d88374416112b118fe98cc462e560e029188c20c43e853d1186cc82c8c14d1351184cc83bcc13e61fd3041985cac175617cb15b04d84613c6089d040e4e84618221f089508c21141c06221184cc85cac3fa60ef29a08c2ed41605241184d982ecc3fa60c330b9582eac3f962b609bf0c2fa411d127e198708ef863fc608b3065983acc3fa60c330719829ac11560c6b16704c7863fe20bc904e482c225dc31fe304d987ecc3fa60e330b9582eac16d62ce1870183b8c13c609231470c324c122530e1845988e841d663d6107198227418d609e295b0c278c103a2361844e8380a7ac30cb30619822ac1c0525618fc18244a72c30c330fe54a5861bda0c5d16304858668c21f0e9f30c2acc14660d8a9b30c325c17fe0a9f04ff820dc187e386105974b1861cba1f929a30c5cf4109d2461871987cca70c30c7510304a1861796081c9830c2bd4101920619220889045f4309330f9987f4c1c660a6b05558e5024743081d1ed0c7f4c17952da1971087eaa6b431723040e49686108609e29cd0c33541a6929a18fe48268418ea08509f50c32cc18660b329b50cea842f5526a18fe98382a7543083304a54aa8610260c031c6048a861dfa1f929e50c3a6c3fd60d4704f64928651420e809c50c2fac14b528a186f58c28617d62d009050c37b41dba0add0ba94dc861ab6272185758291c13d92b218404833242f4a3d218fbd827b418360b469290c5f4c109d3921842a8a48611560c3304c548486103a0d7d0b814b886186608aa9b10cdc043e1126218bbd85e92744308e904cc4a88616a617a49910c27b463820d349e10c2d4c3e252c2184048204c1ada0cc90f8985e94154e3fc18575835ea5f830beb04a34df061ada1f1293e0ca00413d93bc186f68231c114e0b1d1ee0c378c1dba17e29ae0c2dd413d925c18ff18aa046482170298e0cb904120d21c186f082c227d83083304f982a626d83080904098356c13b60aa714a048b06174a280106768d306154e24c185758291a71830b9306fe4a3063fc609b3122087f4c1b7a36009ba0c37b41b3a085d0bf14ad06108a0a9899a0c222c19161fd3041985cac1cd6394195408d90252831f090f898850610e2174505644b90613d60e469b20c7f8c12060b0306de8c90619a609129120c7fc41d42298112c082c2248831fe304d987ecc3fa60e330b9582dac55020913066982c0a57031ff1048782c22470308090614838a43e11358186ad87c224b030dc90b8882142530317c906708314243030ec3058e4fa063fe21fe304848244a4d030cd304be85c0a550308d305814ca061066084a9140c2fc42fe20a711a40c5cc41d01248184488240c156a30818b9587f4c3f153f018fe982d2a5e0308330f954dc0615d60d5a9380c2bac17d60ceb052d88c061d020a7105f84b406134e28011f004940610020deb052d83a0418e20bf09f00c251c13d92e018575833aa6c03172b048149806180a087904924a80610020deb052d82fc42fe20c711200c2cc41d0138018422836625003081304e982f4c3e25) (ReplayFast.packedGroup 6 0x2f6597148dd9617e23ca11a7c4ed9619ca23b895b2c8da43f293365847e8eaa42e06172b0f9587f4c10660b73057985e0476493e659f028244a5ccb1fe30b95822ac3fa60c33053587eac122609e307718310c7f4a0b0504a78de942e9d3fa58457826bc6f4b172318a249e9611fa26050b8183a744742172a9ed2ce6942e7e0b3f12d2c91e4160539a58bb2823f4754a34a50b8187efc11560d151be44ea963fc61f03044182ffc15c60ad310684d29615a624790b814e29616521f290bfb87ddc2f6e0bb5056985cf442093b258ff88386410320e6106744f4961a9e0c4f0567836d412860ad31892c821413c52125857487cec2f8e3f049b12c27ac1dd526258fce838e2744b37210f844a89619d22f910b9548896166e0e2d0f9b4b096180a0c4306718228c11b220f9052085f627f8b2bc504f183b8c1c8635a09de2cf7141dbd2bc5869e838f4103923c59aa282a5a7b8b3c450716832fa6b8b0ce9050c497163fa221d09ce2c27ac2f4d29c584f2824d2638b0d230591835ba7d8b0a850fc94bb1615d609eb04038241c67212ac585568364a658b1fe30779829ac1226084504cc493163fc60bcb05358e912618b1ff10fa8833442fb12f4584f18abe42fb1274584bc83b8a768b0ba9040e4ad163fe21fe306fc823627a8b1ff104248ca426a8b1ff10fa8823443ee1294585be83062628b1fe305e5829ac77092e458ff887d4419a20dd89d22cae1412252a4592608356a648b1fe306498380a788b17cd0fe682b7a688b081305538219c540928458ff182ecc3f660c33071987f2c16d63b8592b082072570b09e307718390c1246081c96c2c9c144a0a1fb692c2c5cac175609e30bc187e4c1cfa0e029742c204c2ef609a7110285e92550b0ebb0fdd8336413713c858f8985d142f4934859b10835ea490b2e0504d94e2162e560b029442cf0143fc530858771882165b420b029f82c31642f3217dd0ffe49c16130a0a451c02829da660b08091b9087c241a8a2b211e1c494163fc60ef305358dde2620b0a6b04894841611fa26049f02c29ac5c0b31d105814d8161dba0b1c9302c5c0c411208189502c5d4c3e25320586918244a440b0c850f894f0162e560bab0b818324c13c538058ff18382c14d6173905918244a5ff30813054289fe656520aec9dfcc274412620c7704bc8dbe27bf3080106168a2841d0239f987188b8a253f3080106f58296c1d020b3104f84dbe6128609e30fec8abe62f5608330ff948be610020b2107108296269f3080106a882d441c4217410740483e612f20c43060282f626ef32b41048949de610020bf10bf885ec4480123798664820242e92357985f8895e614b6397985f58a5e6128e0aec98bcce724777209be9f3ccc9e416052e798412833143f2209330fe98a74264f308ab123c830cc1a463e289a3cc7e74163924798ff185cac11561fd30619829ac3f5625a1048949ee66d720a6a9ddcc22ac1866098b1d5c48ee61a2a31391a084b6e62f620e910564496e646720ee304f185c8c14863eb9840e8bae6179636b98fe982a2c75730ea1140c4aae61bda1fb106dc83ae4107a09629a5cc2eac3f56086b0fe9830cc14660bcb0535822ac1b160ea1148c4ace614f208a3077148ce61756086b0fe9828cc17960d8b07508b3a2627337c90455484e66e823e3985118ef025c730809168082fac14b60bf10fa485d2478730eed0bd282d1c18361f7a9c1cc213c12f20a0e981cc37b43eaa37d906ce82c726fb30ded06aa827743ea92bd9856f835341dbd23d9840482a9c1b4e0aeb060d8336c11b61f090508838c42f112ed99390833aa6db30d190b8c8297413f92ad99c3087c3a65b308010b9685fc417e20eed0560825c41b1a0d54986cc858440c21f0e9facc7fc43fc60ef9054f82b4c12492b599aac8296a66b328e9103048d6617c208fd050c4b5662ff6355985f58251c753139598f8e8340a52b3175d06344c566126617330fe9828cc14d61f0b17548249254b32ea905814c966179622598fe9824cc58b30ee106284d1663ef60c1b05a38ea6250b309331fb487f4c1afa286097ccc331c163937998bd4828e24f333621042d4ee661c1e0d9706db85e3c1b1e0b0f064782a3c18f2081d124c82f24179624990fe985f4475913a998596827b2553308bd065e82c72453309c3058e4f2663e5a0b310bf84d26610620af0924cc7fc417961fcb0fe9830cc11660bb3130c4dc663fc60bcb0fe587f4c1866172b04b58aa04751225c0928cc7f8c1b7a0d02948cca3a45d520c55042a85c0c193a38e8930cc2c2463c20db106784c86611663da114744f0663ffe0ee10620821042f5a17f4940cc339418a930198fe48afa47fd31fd3049982a2c4fd30c511df4c310418a92be98ff8826cc14d60b0917548c7a44bd31f33071982aac160531e98ff88a68418a20a4906208210418aa3e610bb84cba65182090313e88890259d30c55042a8239471d31715040e4a3a6167a093d040e483a615c20c509fb4c24cc3e661fd30719829ac15562ba899b4c33542e69236997548f24415152d698f88821426ad30b1d12b4c828417c5396984998314252d317890bf08fea242d30ded040985e8c10c61f13058e8269c17d608c69134c7db415d93c698409833ac1bd60aeb05f582e9c134e25709034c33d42f193fa9860185e241c220b7493d4ceca45a013ba98f8882c2257532ea90b814cea610262d0104f682fac148e3bc1057582b0c154e1f1290d4c7cb4165a0b369754c7f8c11a632409354c7f4c11d53aa98fda823f42eca3dd09154c354c3ed93ca98ff8829ac16d61fd30719821cc3f660b0918f085f441d11372996808355476530beb0bfd4aca61cda1f129994c2ed41a2a252905814b4a61ca61f129a94c3a24161125298b9587f4c17161f8b046a832d27c531fab07714b8a62fe236299c508b4024c530a6b070c87f4c19e5322984008202419d60d5b074085f843e113829840083bac1b760e810fa085d04147137c986198262c3f293bc98f9585c0a5793172d069682b7a4793)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe810bd8829c479fa1f089cfec200471fa3efd10fec26041d013efd84048204c3ffe17b10538831c43e120b6f1e7ec362415da17a5127ec2d4c3ed938fd8400820243fc608130fff8acf4122608930f898f9f4103a0ea304c083a042f620a710f8485efc1b12217d951082bb27cfb08010ff88202410261fff05e587f2c3fa60c330b8582ecc47920981074085ec43e120889049883624161217a505c282d4c4c020aed06d74b6f612b63abd060d822f4194e0be298dec20242fe20bf1071887c243e920aec9d5ec37b410b6095b05758306c2e8e0ca7058e832f417c528bd86f6833ac10360aeb060d85c9c198e2a9905f14acf6194639ac999ec229c5aba08bd05f14b4f61b0a0d989a9ec200410120aa704d38369c15d60beb060d8216c1bd608db0bf882fc4447b0e8104388b0f61c621f089a1ec7fc4180a260106a182ce4170a17d9051882c226fbb1f231cd649f7610120ceb06f582bac17d6085b0bad85fc417e20d3114eec21c43e1131dd877085f5243bb1fb9067c82de43ef239ad058185cac11561fd30619829ac3f56084f0ff187c8c124609e315c885cba5ebb0a7904bc8315c5402085695aec5c8c1a46369c91aecbfe42f493d5d853883a025abb0ded04638229c72bb0b1d05f182e741bc5215d858e8f97615d61746972ec279413da0a4717628391a54bb1fc90fc84c976100209e50b988355468bb17210740491761b861f3106f185fc4194e0c1b04ad4be7615720cc5045c49e7615d6085a9dcec3a8c3e192b9d84d087f242ee1239d8687886727b3b17030455830cc3f560ee30fae83a844d91219d85b385c3c4d392e9d8bbe8244a6d3b3bad123649a763fc63b1d06de8ca761206172b045582aac3fa60c330719826cc13161f330750831546e3b23c9062083142763b3ead042782b4c63da27ed1c8e8d476162a3a6d1a364e47674da0b030b9587cac11561fd30419830cc18960bcb04a587eac103a0c9d044e87e543ec63f6d05c0837d4191d3fed8ff18324c1d2617f493f6ce5b453da39ad0ff18e9b4160608550f95822ac3eba316c94f6ce9b4503131ed8b8185cac3e5608ab0fe9820cc18660bcb05158262c4eda0c8f1c76833943f2938ed8bca85e045eda0a4304ce4fdb62e1a08f497b6c2c541039376d8572831524edb0ad30b8189b247ba2172b0fe982f2c162a0ae5040e4e5b6193a3a6d062a4c5b610660c3304d587eac3ec6274518d64e9b61516098b0fe9830cc14d608ab152c4d1b63f021f949236c7f8c122628850fe982f2c628a081d04f18b6844d013bad8535825ac3fa60c330b9582eac3f9636110b814e6b6103a2e0505e54c6b619261f4290d6c352416113ead85c88e1845c5a30ad0569830941c4a232d04db4f2b615c20c510599830cc13163b2d062a4c2b61d4238850fe9826cc47923f511d96c31044bd20c509996c7f24465b09a11e68831541516098b0fe9830cc57d20b3314c04f8b659220b029716c20241bda081306968fad4619a0d1d04c182e0c2ffe0d2f0569887343e12399506a282fac128e0aed040487d2412da0bf1053f8216c69720aeb159c82eec1b721f6e90e6c20041ab6175b057582fac10b60deb05f885fc42e622501074087dbc14e22e75053f4c336100208091b3a87cc42e62384d13da87c241ab60b5b0bad82bac13d60beb042d8291c108e0deb05f88f434168a0bb71d26c3a0414e222689926c29ac12d61fd3061985cac3f9621209c26c200410120ded1f0687c241ab60b5b0bad87d6c11b60aeb04f582fac3fd60c1b042d835ec148e089b045d837ac1a760da705f885e947a1a248d065482aa4150209910bcc4923610020ded040983a0445f20b210710821f42f320ae91586c32143e260d5305764f43610023661043b82b4c4a020e8104e7829c467e93e0d91fa8d98410ee0ad31cca82fac128e27f505f88216c15d60abb05dd8249c19b20aed06b6825b455722bf493fac7ec410e22bf584e78cfd65cea0c2e91fac37b4102638f51cca82fac12760cbb04a38209c75ea087d053e8af9415d93af585768abd610120ded0601835b411922e8505748fc1271eb08010404837b419520aa90ffb82b4c52ea0bf1042d8296c15d60beb0f9d8251c2f3208c905764a5d63f620871073b82bdc5ceb34b9159c4d9d6101217f1042d8316c14b60aeb04f582fac1ab61f3b0f8382a9c1d0e177b04a387c24776a27b591bc82022776b17a506f68204c15da0d6d04b682bd4141a17930f89821f414fa2be49f5ac200410120ded04098300c2e120d310bf88216c18b60a5b072d82bac13d60beb0ff5833ac1c361f1b0f9d82aec17760e7b0f8385d1c158e0aa7056d85f6c1b760cfb07438289c2ef60b0704a38271c15da09ed14ea8bb54123a087d053e828741626092f05ba8ef545fab0c590fcc8248413213bd58692829142f123fa9056c82444186a090d1bcc8208a53ab0ded040983a0c1b060a0c976ac204c18062e55057a832341cda088d05468bfe47f521f130bc485e9416ea0c35048682f0c3f860bb71daac20041bda0c03074082c7419b20ebd18aa87d141ad20bb898aac25a411420b99061e4b95610020ded0506830341cba34550bc482304186a0a149a2ac204c2f26170504114a156101239951d1248156182a0c0c9fcac37b46d2a08129bcac20242e4e3a951b104ae561bda08130bf18378c1dba098312cac394c16c539958400837ac14b60bf10bf885ec46901369587418260c1bc53a9584048229c194e0beb060d8251c12b60eed0fa482fc2512b08010404837b410262d0105f58366c14b60a3b07138229c42720bf10bf885ec43e921fb105a4832c41dda0cc105238391c15d609eb071d87cec154e173b0f8982c641dd22fe5180ac378c17c60b9d05114bf9610260da3052985da414b12be5840487eb412da08c9043f831641a2a092f19ac822442f963281075a4bb9616c60de29b72c2024131217f104f68cb965f820a5a9172c213c19f20a369672c5d9469cb0d151fb2493965a022e2905f5837ac14b637649fb2cad944771) (ReplayFast.packedGroup 6 0x2c1b877087e426837178905768d10c11c21fad0449892145fe638d112c287f4c17161f8b1b75897ac2fce08d518f5497ae146a1f930bc18c49263d71ff10bab82c243e220ab49b75c7ffc1afa17030f95820cc410a178b05658278c106a0a4305d64a3ae100208130fff820dc153e0bff04ff82bfc192e08df1b14826d416b23e331c918decc2f120aed1a218cc2c11c20a1105a987db411260e2315a983a0414e20d7d064a82c0c189a1f2b0772833d410660ef518e449eae45560b9f0ff885e24688608e1124282c245d560e7d0fc985e0c13c623c91d554baae2e061fd512e887caa75571fab061982ccc636522ab853a8267c59573a6d0fca4d2ae1bda178304a18390c3f261fef073e824342e0629610b9582c743fa60d5d14304f4ae13c60ee307218ad4a4a5709d10718824c41a623b8304278c32c499609791d658a0ac5e960865073287e7c6857094304f18da841be9282b8ff187ffc3e060c8305418304c1b7e09e30bd587eac10660c330ff98252c159608ab0bec837d413ea0dc50bd6827541baa17029d65c26fc128609e30fd5830cc11560b591ce44932e2f5e0baf04578bd2a61970b2904548efe411ed2f4b8bda8a52c5d163d4b05ac8365c56a630849ea5c2d644a960e4318924952e1d5e0a4318924a52e3f8a0825053c825e43e5e0857067385cbc62862501065782fac2ef60c4704a38b404688617a5053a8224c62460a4505578e22c1a1a0ecf15a98224417da0d7d142c8bac468a21f91150882f8411d12e8b8ff887f8c1df20df90ff787cbc12862f449e45c267410720e2b05198302a71171ff10ff182c0c2e561fd304d9829ac11d60b0916198244a66171fe30bbd8251c688617a505768224c130a1fad1085c2c0c45a62e0b99d885caa6c17080906c4822142fe20ae9042d82bac1c752c0b853c825e452462a0106574a02e1026094704d38df0415d92ff39f168e6b26fe70a47057649fce10020c710590821643e8923f38400837b4102617f105f8838c412620d310740827b45a020c71052382fac15d61f9b07138229c5aba0d5b0f9d839ec17c63633056e8c74c1a261f449bb9c200452e62d0105f58366c14b62a730bf88d34c1902285506584a5ce10120d891714485ce78660a5b07138229c2fe2329306f14a9ce10020ded0409837ac14b60e2704538b5741d0217f106f1830742f2625829bd9c7fc47c660acf047e8fda42e060be10b9587f4c136639b3858488f2463671f110fc8486ce101232b305f58296c17e217490fa48b4ca656708090bbd8251c2f4a0cc90576492ce1bd60a5b05f889de43f62172e9f99c23f417c228889b99c20245842293305f58296c17e217491699c5e943ef60c1b05a382bb2526708130bbd8269c79093e339c91829d4117d363386f6888cc1bc60c1d05114c8ce4af217f09119cb57478670beb1a214b0ce188a39d29a19c204c3e26383385538a14c1d4d30338b938229c194e0aeb05f58306c19d60d5b0fc38251c12b62dd38bf882fc45ffa22689ce9c31b418a529d386a18ab1263a708010bf882fc45ffa298315698388410b12ad3840082c8412e122d385818314c4d52172a9a69c20242fe20c3906f185c9c15d63f5386758356c6ea727790f8449d4e10022d5304044ad4e1c4621dd1f0282e3c71252d538438829c43e120d5b0bad82bac17d6085b06f58f2641d012653840482fc410b60aeb06ad87c1c1b0e1f09067a825b4109928538575827ac148e084711344be4e1002080906bd82dec2ef60aeb04f582fac19d60d5b05138296c114e17f105f88378c4b060e810bd887c241262329386988288a45270bf1042d82bac15760bbb13d84e24e59461725045287e3c6e253f138bf88ed8c17e137138747820041bda1fff1b09832a41d520df70be98a0043fee0ea71bee827ac1cee17bb04dc4d84e10121fe319b18ee0c2fa6280105538269c1b4e0aeb05f58306c10b60deb046d85fc417e209d117fe8ed8c5ec60e7f04778325c567a0ea304898207417961fcb0fe9830cc2fe6170b0b9582ecc2e060c9304c98a38c3f5e24e393bc824c43e1128e3843c85f64167223c904924bd8e6fba39ad0b91835ba76c708091ffe8940266c71fff14b18263c2fa6172d061f8fe0c735929638ff185d8c6fba39ad0fae85c8c12460b031d368244c7b4628010b96830b41a5a0ea704d383b7c1ade0cbf04f582fac63da24790bdd837ac3efa29a29ed1c7ffc2f7e0a2d18518377a73470b1105644a68e70720b671d5185ee453f20e69186c8303a75470801063887ec41d0223d904074b28e3f1e3723074787ffc4146098e9851cd47410a920a38b9687cb462861f0e9b91c3a3c7645272384bc8ad7276470bb716914ac8e16120b85130048c8e17e235c905dc4b48e42863b831f118e6b272473143061f4a48e473a0a6e9891c204c42470d1311344f88e1aba26230f918213a4c4731430427820043fc608130b918248c122608931c618870c53860bf1042d82bac19d61f0706c382a9c3e260a8f1a61839b41d02084d0b98833d253870a8f07388383a438708130bf88216c14b60aeb05f582a9c128e1f130547839b415d934c3873683254149938c384008204c14de0edf073882fc410b60aeb05dd83bec1b0e0aa70f89839b4128a0a4d0bdc87c841329314385ca88e724287360319418ae0c6b0639ad06ae83a8c4a06270305f88bff4151d3443840985dec128e09a70bd28f08415d93f838fae8e9b43f2a1f81042a4ee0e3ffe098e95c1c5d6c17d62a8316ae4f60e2fe22ffd05f84d60e750617f092c1c5cc416620a2294c1c200410121f0904b8838c42f36362507404ea0e4e062a8386ae8e6b2650708011cd6835743eba3a6d128189c0c17e209810740831c414de0ea1042a49c0e1bda085b04ad82bac1836174706538e5726a07096d05764940e1bda0ceb040d82bac1836172706638e5726c071fff199e8a2f417d6175b0bbd8311c128e09a716de85fc417e23bfd050b8e7f27ffb1fb1161e4bff6100208090538888f277fb080104048204c637a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9f0ff7823341bdd204f84668323a7f1f09ff05ef82334137d278f857e8cda2771f0ded04098a7dc12a60b1d0b8e8a63a6b1f080106bd89c042ef5298f84008204c5a1e0bf1042d8296c15d60beb06758361c2ef60947074085e94168a0b5305268325415da1fff0fbf833fc142e09d7050f828bc1bbe09591c304b43e10021fff0538839c41d020ceb13ee82bac41ee085b06bd8291c1b1a17f10bd2824c4168a0aed051787dfc19fe09f7052f82bfc1d7e0daf05b78256412f209430bda88214160608e30b9587c8c474129f7840087ffc14c63577107b83a54112a0e81067582bac10b60a4705f88363415da0aff075f823341bbd20f784008204c7b6e0aeb042d835ec17e217a5053882d4c68ee0e809abbc200410260d3113ee85fc41d02085b052d829c41d2a0aeb05f58361c2ef62a2105264b1de4e6e3b829a3bc3bac2fd627dd04f587fac170e0c8710344bede10021727065382bac18360ceb04ad88c027b6f0801067587c1c1b0e0e81067a829c4189921b786f687e8c64f638b7058e49ade2e8e08c7066382bac17d60c1b042d85d6c10363d829c5bc230c520e0de2985bc204c14b6270305f58254c4c41273786f68204c51ce09b51beb838c42fe2085b062d8296c12b60aeb04f582fac18361f870ba382a9c15b617a705838251c194e2a670f898c19c2f120aed058e85f845f4e1f6c9bebc204c660e29d706898e01c1b462f9310b985e9412620b5319194a75e1002080906f68204c63ce08931c4b8d65c1ce20a7116a383a0419d60deb040d89f7415d60beb060d8216c17b60b3b047d8381c148e172706038331c2fe21fa9057682c7413a2098905c683574424e28bd066a85e0c17260e150b9a87c641c1e30c706db8363c161e178f06478223c141e080f043c85d941ab208fd0ffc8e6b41b523c8a9acbcaa5c16b2319706ab8fc5a632f303315438363c16ce0d97048785e3c498d2a9785ca8f25c16b224969e4bc330c6066212715434925e45ce3f169c4bc37b417e2244710ae8216a7e2f303315438849c6d4e0d8f05b38243c2f1e0c8f054782534598d251784d7825341d5d2917840087e8c14e20be30740822f4582e27e704044a85e1b7e094d063f4885e3fde094d040f4b05e10020c0305ba8341c2e0e0aeb0ff5833ac3f0e0d471d2649f9e19d60deb057582fac10b608fb07038301c2fe20e1504c48cda263cf08130f8989d1c134e2d4705f58940275cf099f0fcf8253410bd22e786ab8235c129a0cd69a73cb4ec77060b5918734a39e73f22ffa9873c20044f4e0c81071885fc410b60c5b052d8256c15d609eb05f58306c3f0e1747055382b6c2f4e0b0704a38329c6c5222671533c204c1a2634429133c37b410261f130bc48c8a460ce3fa7058e4c19e118637410fc94fe9e62462fa78fd18b6f47f5127a784098bfec136a330710d38344c700e0da310b9824c4534f17f11e198296a434f2a871223836dc754d36a786618370c4e8d3aa785b385e3c614e2501073882fac188e34469253c365c181e090f156c4c29e5a8e274704498363c1b2e3b269393c21b445a53b27848788c9a564f17d91d8387ce2464f2cc705ca8c0cc7c4e2127066182a3c648e0c8e9093cf7041bd93e2784008202410261fa305388378c1d020cc305c9833ac1dd60deb05078323c15d609eb05f58216c17b60b3b06bd823ec1c0e097b060385fc43f5217a5070a8335413121f190fa285cd4101e0899044787fe466c932c7874088b1e15da24c106754b31e60661f0f1263c22f417c60e231c454c31e10020e81112387e8c517a1f0e93a3c204c47761f13069882a9c4f3a17f096a3c204c126217f1042d8316c15d609eb055d82a9c1b760ad90f8982b0c1271324786728d392448f080107408b94412e1344784a3889a2488f0801040982fc410b60a5b04ad82bac17d60c1b067587c1c1b0e1f8705538251c194e0e810f8982bb43eda1fa313438378c19860cf49343c7e8c1d2a0c4c9543c37b4163a17470fa38231c198e0aeb04f582fac1836085b05238211c2eb6081b16e94ec1e4d4217f29583cc5e417bd330786f683074700e2ebb04618a41c60660de29483cc9ec6e821f931e3482e9c2f4e1fa70575827ac17d60d5b04938316c7e263a7b0bf84e01e10260d1311198254c1ca62d3297fdc20041bda08131b728f4845db217a507408d8a42fe20bf10498834c41c420c7105388b40413da0beb05238391c3fb608c7071382c9c15d609eb071d87cec1cf6173b1dbd830745aba095305b14edee1bda0813058e8ef043f523e3905c987c641a260ae913f982f7447e53e7b919187d125cf71ff1059982ecc73653a7b85f88bff416c5327b840085c9c194e0aeb060d833ac124e095b074082fc414e20c7105b14deee117a0be3061e85c9c15d60ac691ddc37b410261f13175d82a9c134e0c1d057582fac184e3e38975dc200410261f13055383a9c134e0aeb04f582fac10b60d2706f5894045aba0bf11eae82d8a5e7708c1048a4dcee11860cbd0bf14ecee3fba0b54959dc7f4c18660a6b04558d9025a771fff129585fc410b60c5b052d8396c15d609eb05f587fac19d60e1b055d82eec1cf61f0706c387e1c2e8e0ac7055382b6c1b760cfb07438289c2f4e177b05838251c138e17a517cd87f14104a2edb04c78d8a4136a36da976dc5fdc51d536db853c8243c2f1e0db706c78d36a45b708fd0b8188224143134db85878204c2f120aed1a218238416a6089318ad8365c16ce088f07078291471160c0f15a98224417da28590fc84c56e10020ded04ba829d41c220a3514a587db45daa0e811f6285f0c14e20cf5058e83a54189a0e63062b8a48a5f370db714758ee0c6c5209b505ac8fa6c10ca0c65053283b9c1cae0cef072f85d7c4f553e9b8ff189a6c3e063124934dc8c6c3fe21fe3077c82fe4123e17891a218a26c4bd617ee944dc821413c617831a5587e4c3e5e0d3904d482464420a0e4e918dc7fc468360e1706eb8e7246286172b055582f7c3fa60e33053a826cc3e660b3f058488f243e22) (ReplayFast.packedGroup 6 0x1f7d17f956186102629730576826d41ca60d532f909fc84d78277a106ac8203aef431ff139d09b6841a020b01068485c5c433a0de6b9d0c219419de0e5f0baf8217c69ca099eb6d0d2284e3420977048f87c7c153e1fef0f97837bc12f225b8b8d0d8a8412ea7aa12f508e2942eed5ea186cb89a7472460bdf065799a86410a46a184bc8f4aaf5430bff06df87f7c199e17af04bc8f692c543080117ea8d984e9420dbf1db287f7ae9430db715838365c4d3a0adf0657825e47cf148a1867b83b7c103e0c7f066b8c50afe43301506f657c861bda0c03077a83034141a29df05b2839742ec60be31381837743f32722105ba82d6415aa0b0f309082d9ca242081f289083b7c18fe0cd70fdf88184185d512191dc87c3ac2435c2105b39b8842f1e6620b710c247c1b9e0def04488cca2cc431fe31253836f41bae0bdf1974838bae443080104ba82544142a0c8106c8570863ffe081f063f85d3c139a0d593b005108669ce2c7733808ee0cdb826bc1069885fc45c52085b062d82bac13d61f07056d833ec1d0e0a27057a8b952d78363c1073f83b7c119a0cbeb1e0d7704187e094d05df577062e9a2bd8b6e0d8d04a9026c8120a09a704eb02081f063f9c702d3830a9f05ff9c7062f6a0b590404837b410260c033da0829d4de827d410bd2835ec16f6177b0fbd82bac13d60beb060d82e6c1ab60e3b0f9d87e1c2e760bc7052d82d1c7e2617f105f882bb412e209890fb68354c1a2622f92d405bd0610260aa71c1982bac1af60a4710be5ed067a4209ed0bd28291c15d60aa73ea058d061a624a810bf85f50610020809254085fc417e20e310498834c413125481364095604448e1721372090506192e1fe706a68205adc83084f040998904168a1f1304499d604197e0d6f04d78250c14f23e2eb120dd604197e0d6f04d78250c14f2444138c08224c7c5d444186f68204c18060a751680827b417d60a47072387f6c2ff60aeb04f585d541aaa0e3b073d8201c2e76090705e385e741dd21f45066a8344c166a1fa9068c837f2eb030d4d0647556061026250104a282fac3e260c4704a38c48ae3030ded04098300c3e260b5305768291c1c8e0aeb04f5838ec2e760bc72d40c3ba46db27880a540c216c14b60aeb05f587e1c128e31231a215b20613fe1fbf06a6826faa9030837046b8353419ad7881af80982041a9a0e3f06179dc042e9d6081845f82cbcee020aceaf80c2d3c147e082f3b80c224451824a00b380c34344d6e21df107f829c41ce27201330085e9477066e01071885fc418b60a5b04f582fac15b60e8704a38c3fc10021789057682304171a0a8d060699002dc033b8f166f8967aec031f4b159d8232acc03177b1ac782fac1c620a5b0bf85280647927400b900c341c160e0aeb05f5833ac1ab60a5b17fe85fc2e80308fd05f08e3fac8033df9053a88bfc10260c030f898967c1c6217f1042d8316c14b60e5b0575827ac17d61feb055d82b6c178e0a270bd38251c3ff60ad90bc482bb41422382906c68d93c17fa0c230fc948bfe10260d131dc7838c4534d24ff983882f3a71ff3f690fc84a3fe18860d92987fca5a46c5120ff860182fc410b60c5b052d8396c15d609eb05f587fac3e36083b071d87cec15760bbb073d87c1c1b0e17c7056d836ec19f60e87051385e9c2ef60b0704a387fec2f4a09851dc18d8a4136a3e3f15338967c1c621789070885f8416ea080106f68204c3e26259f0640838c4132217890460828443e820ae9139f831346c9e0b55067a82c74121a0ddd056e87f0c10b20cd91f3d49cfe1bda0c03044a82c743ffa313f0fa282da417720cd90be1834e2627f0a450bb4821627c7f080106f68204c18060e2304a987c4c11260aed0fd683234131a2bdf071885e241c2217e1046082dd416aa364f1b024af7e47be0b951d6f48f7e53be384f1fc78b13c16b239df908587f8a53bf0d31172a4c77e47921f9090efc2a9c6a7a0aeb05388216c17e13adf90af8b37c17e20c5b1ce28e37a59bf0801053882e34658d38df8400837b410b60c5b072d8d8a415d609eb0ff5829d419d60cfb0ffd83a04192a364f058e824541dba0b5490afc7ffc1dea0d31076685fc45c5208cb06658316c14b609b50619838cc13d60beb063582b6c1d0e09470bc482bb411c20c8d13f7828342f061fc31c1c8238a4b3f0801040987ffc755e0bf1042d8316c14b60e5b0575827ac17d61feb06758386c1c761f3b055d82eec1cf6080706c387e1c158e17c7055382b6c1b760cfb048383a1c144e17a7054d82c1c128e09c7074087c4c603e26ef05ca832547b6e0ef5069883b342f1208cb0470830cc7fdd301f8fff88fbc15fd3fef9b14826d447de27ef841b82a7c192e0b59173d48fbe1bda1fff1dd789bbc1bbe08cd075f834c440de0b1d074a85db4149926ef8400837b41806362905768ddbc2f120d311edb83a541a420b1d04a88a5844f1e0b749bb7c200410120ded0601826245f5e0ae911378f6dc1d2a0d210f9082c743ffa08590fa288c8c19b217c30fc9829741a71226f972a8223440de3b550fe1824343f260e35050a481be52c20bc304864bebe18060911040882dd2775f1fff05ca832547b6e0a4d077a834c41d9a17890465830cc11560b590bb68db94136a0b029d57c2004101208130fff829c41ce20e811a9e833ac1bd627dd0f8982bac17d60893042d82f6c16760bfb05238371c184e0ba70bf882744126209891d178263a7c5f362f1717c821411c5362f8ff182c8c7cc93a2f86f687ffc18060aed168087eb41b1a09b5112782e5414ea38391b2782c7418461fa906ae8fb1416b20e7d05fe85c0c1a32172b0f95822ac3ed21fd30419830cc3f160bcb053587fcc11961fab0766837347c9e2f4f18678363c469d30cf8ff187c0c110608e297a7c7fc43fc60ef906fc87cbc128617d891a7c7f8c1226394f0b94822a45b09394f840e8290c11c60b2307074f93e18ca0a65045a4d93e1bda296105aa82e741b3a3ec49127c213c789f204f0f874b13e17fe0dbf046687f7a709f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc850f829ee22a3936ec93f648a02a83930d9505aa5fb261026179305065bb261bda08130f9883364ae920e8506898224c2f262ab90576820343f5a2af50bf282c741aba64c92fa4983241c7d64c98ff19c324649a09130bc282114139d70c98737836143f9d60c9afa4839bc114639deafa4c7f8c649a091318e288b4aae930c85140559d2610021ff10ff1827e417f20a9f040f85fbc15a62085302487fbc82920e4f17429f9241ada1731074085ec415920b1107488373c44220b02a0a4c2f8445b57e49840082c14190a2e8506b69a9243fca784907408b6e41dd16a498400837b41c1a178304118238c183a0b9d07118228c16aa086f06ca85c8445257849860187f942fca0d1104fe87ea41631604986a683b8c13c6172304a189e943e5e0b05072759e26101223790bd25ee26f1025f0135c4cbfcc7a4a38d112a582df45d914389840485c24111248d104698334c15a60ec50be283094144a0e250bda8ee0c9d12084eb0c4c214483130d810fc85fa2610120d8905c490ac29d134ad12e989e2c41b1e7b0928449ca242e2e5a090fef5ca263e1e1ff10ff187ffcb412096105b0834241c1209130735820cc10960dcb055a832d41a2a0a6ca844c7c04110217d71f408215c14d6096b0fe9830cc2fe61fcb3e845ec26126217f1042d8296ca2120aeb05f582a9cbbe17d098404837b45c8a30c50bc183a74103a0d5d058e944242fe20e3106c48cc1aa213085b062d8296c12b60aeb04f582fac18360aa70bd38251c194e75f0ad04db9c4a3e217f1042d8316c14b6095b0575827ac17d60c1b0f9d82a9c2f4e094706539d7c42f1e0ded040992fc419860ec305768d10c3e260b1d06928d82c90620d5305f1837743f3224a6a5f8c243c3fc6091305478323c129a27b8aef8c204c2e0a0ac333585d7c61bda081310938378c163a48311ba08c2dc7d8a1f12a8f8c7fc410120ded0ff1827441c620931069883624660e0b1d06ae9f5c4e9e20df904bb833bc3e5e1fef110b933c416863eb8a678decc42fb174f18ff18204cfae209130535825ac3fa60c330bf987f2ccee253710bc18ef04424e0beb1a218344c60656771863b822bc135e0eaf128b8207411ca34e4a9b8c20e4165277311da25f5c63fc61fff0f818320c150617af06df8a85c2fb2080b0505830cc1c660ecb06a5827d41bea17650bd65b9c610120ded0ff18204c43be66012ad8827441c6209310698836241312330717db82c743f46212705f1885cc2f060b9304ee8344c7b6e3897057582ac41ce22917064d8291c12a20aed058887eb4121e73b1044182a0c2f5e2b270bb75cec63fe21fe30489839ac16d608330719839cc3f6621acaad8c5fc410b60c5b052d8256c15d609eb05f58306c19d60adb0bd382c1c128e0ca717fc91ac42f4966b1953387c4a8d630801040982bb468860b5318338c3fc7aba3896a158c5fc418b60a5b04f582fac15b6094717fc85e2289630ea116b45e2c6101208130ba387d1c4d6e0aeb04f58216c1af60a4704238f3f42fe1773184328319419de3ae716555ecc62fe61ff30fe9820cc14d60e8b175487fbc442e3ab8ae98c29d49c6217470fa38231c198e0aeb04f582fac1836085b06bd8291c108e175b040d85fc477fa0bf0a718d5f4410b60c5b052d8396c12b62dbd0575827ac17d61feb060d87e1c154e0adb067d85dec128e1ffb0653920c42f4a72d10718980c29063081305428b4a415d9603184048204c1b120aed1a218394c436e3122abe8c20241bda17f105f8838c41a620d89198382c74117a65d10575823ec17f61727048a8ecec17c565d184008204c19d60d5b0fc38bff41d020b210b909db4415da1f6d06a98394c6f7576d187238251c13d60beb067d85fec122a0b54a568ca5cc51cd72d18400837b410260d2504a987c4c6e760b1d109387f74117a0cc305aa8bcec2f1168d1856187c4a91a308090409910842ff20d2506c485c14110a0a8505c48d82c2fe2085b062d8296c1cb6095b0575827ac17d61feb060d833ac3e361f3b040387c1c1b0e1f870ba382a9c10ce0a1b056d833ec120e0e87051382a6c160e09470ffd8329c3e260853257082e5416b217b5040987ffcbf225591050f9d14415da0e5316de5d1463ffe0a1f054f87cbc5ff20979057a8207ce02220850ff78250c1a9a09e2afc8c204c3ffe0cff066785ebc52e62ff90576829d415ea0c7f072985cfc5b7a08fd380882ffc1b7e097906a68ea92ab231fe3040997c4452e62ff90576829d41aea0af50fd68394c1aa67f6116de893fcc522701106db92a44f5230dbd05de892041c5d4a91a94895204f1015291ba4892242c5231ff105b087d9c11ce17e7047e89202e9230837066b85e5c10ae20851b8c825e47f894891b04099a841d9e0aaf3b808313afe2320851e9557c463ffe1f7f050b8275c13ee0a5f0fa7836bc10020ded040987ffc19aa20852cf082bfc12f23d2b2008828bc88220d0d320883b341dea0943067a8238c1c467211069f92844fec217fd06a982c742f1a0de5064a85cd41d020a5d0760528461cea0b50b908c7f8c11fa17030b9587cac3fa60833053587dac53a60912b208cdd44119544118fff82bd42f7e0d4d075f9c046181a0a0d0bf28208a80231ff10ff18cd0451820b09058187e141922172b065587f4c14660ef30fc5829ac3e160d9904898249418860c49047183ad411ba0b0d0be087c52b3c3080106f68300c5b7a0da3058e8dd04197a17e3072e825742e6a0ec105aa87d541d02177506908254295c31fff2fb08bfe4142e09d7050f87d3c1bbe0d59063a87fc41606172b055583a843fa60e3304d987ccc161223c916b45fd865faa0800afb0c7ffc15ea58610fbf833fc13ee0a1f052f85efc3e9e0daf06ef8356418ea0ded0fff9c5842e9a094d057f83afc141a0ec3058e8368c17c60b6d10505c5863ffe7461057f837b419aa0b6d3d30828341d860b1d10508368c17c57a6186f687ffcfe420ebf06d18b394163a0d3f1ba085cd41cba4c618bce85f8ae8c309791b4e82fb47b3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe71074082cc42e5d4f0590ce8b02aee0b1ff105ca9c1e43e02088104688334412120dd70beb820dc15a67e790bda95fe411ae0b59104296414c20a7105062b5641619ae548115ae83b8ae20b080907389b812c20b080927fc8877cd40a6e0585f89381610b60a5b057582fac1ab609471a8187c22d40b0801040487f8c10e20a710f848356c2eb60aeb05f58216c148e0deb0bf89a0e41d02089305988215c160609430b958238c3fa60b23188253fe619ae5481159c55fe6100208090ff18204c1dea4079283c829d416b220853208993e417d60deb052d8e6542fe20bf10f8487cc42e620d5b05ad8236c10ae2501074082bac13d60c1b062b829c41af60a4704238369ceef20cd70fcb8228c8d527c99047185e94190a0c430f8982c0c10a62e0ab27cc20242eb6093b065d829ec128e08270f84886cc1a4a6d79062b9dde475ea1f96bbbcc7ffc11220d85058185cac3fa60ef307058b4f43e7208dd045182c8c1d9a369cb6bcc7ec417e2085b062d82bac13d60abb05dd87c1c2e8e092707438d40c15ea51c8bf3cc202410261fc504128bd7412f20a7905f58215c18ae175b06ed85dec134e2d010f84826d414ea1fb1072285d5c2f4a0b050f8285e5c3e26740106b68e68ae0f3178f3fdc541e65a020beb142a501e61aea24e4bfdcc2004101271b9168082fac1bd61f9b052d837ec2ff617f105f89b6e41d0217b11d1250ee612de0d6f06a68c9e2db730801064082b046fb20d5506ca821c41ce22ffd15228cb62e37308010404826d414ea0d75305485fc417e209d10558920e41a1a087110ef829c41ce21f0906ad85d6c15d60beb059d8291c1bd60e810b9885d0419820b311c1c82d64d0720893042787f8c15a651392b1c821941cca0ee7072f82e7c3f3e08af06378250cc672091305918b8bac6731ff1053582dac3fa60e3304998392c2e561fb305fa85c0c47920ead05ea8c6cc161151398ff79eaa45e9e0c850ff987c6410660e7d1de4558e61b6e0d8f3e1c8f8b4c4720e0f0f918b8bc12860a0eb11cc7ffcc8220eccbe1cc383cb8731fe306478223c141e324d10428250cf073091305918238ad07327f90409520e610127a193e4c827a4ff3275d92eec9f76487b20aeb06bd8291c2f4a17490f8482d6c13d666a8b9ecc213ca7b30a79070758f6615a6084ea1eccfd4c10117dd990d999362bbb308090fd8829146f2175d98bfc83494160a0c8505ac8202470720db7242c933643f621f0906ad82d6c15d609eb1bf98211c3eda0853042782b4cf9b209bf1ce482ebcd90209431ec85f366191e25a506a682a3a99b364d9042782b4cbeb164d98400820243e120d5b05ad82bac13d6099b0bcd832c419020970afacc20241bda08130fc487d242f620b491bf982bac10761f3b0ba382a9c10ce1f1304299be642ffa0b1d0b8e915643f3e7198a2acd656410a65e58acacc31941cca085f06378353411462b39156487c32bcb37a59070b8205c19ce4141104289c8c4e897a598ff887f8c1606172b0f9587f4c106609b3053587dac1b1e2e6505848244c1a9a09ad0421838fcd0b3177d06c952166153e081f0ff782b4c1a9a2e8abfccc5cc4efd26798b7ccc37b414b21753041e85da2cf33080104048204c3e120d5b05ad85d6c11b60aeb04f582fac18360d7b0523822ec108e0deb06d383a048d5217a5158688be2e3330ad3058185cac11561fd3061982f2c14d608cb0fd58363c103a1fe30fff8b99412260ecd0b918238c18860a0ebe4cc20241bda08130601934643e92174905a49ac6415da0a47072382bac13d60ceb071d87cec2f8e0c7b13bc82ba42f320e85062c85f741a261ffcb58cc37b410260c030bd28dccc1af60d130575838ec42494d19840487c241ab60b5b0fad82bac13d61feb06bd8291c113608bb0423834ec15d27619235485e92ec33081306929fd8445520aecbd0cc7f8c16b25bc906db916a42ff20d2533f49eaa4d0325ca92c0c82b4cd4d217bd059f90524119d581984ff98202d03377e9040487c241ab60b5b0575827ac10f60a4704239bea2efd308090fa49eea2cfd30809058283214f5d2173131f487c2487523994b1f4c20041bda0d5b0bad87d6c15d60beb0ff582c6c17b60b3b05fd82a1c1b8e0c2706f58221c1a760e81057a83ba42e42784905aa82034173a0822bd74c200410120ded060195da43e9217b1140582bb417d60a470723837ac1bf617fb0575827ac1d020e3b0b9d82f1c2e820cc1056083ba4163209fd060e83674839157698400820241bda0813060187c2468660d5b05ad85d6c3eb60aeb04f582fac3fd6099b059d8291c1b8e179b061d85eec1d760d3b065882bb419b20ee9064085d0419820e5304b882c64137209fd060e82da2d4d30809040995ea43e120d5b05ad85d6c15d609eb05f5821ec148e084737d497c04f1020aed0fb68214c1a260e85150089694104a4228b7d4c204c3e622123074255ea610121f492dd49eea672f23994add4d7c04f1027da913bc87c141bd643a985f58a02afb530aed0723827ac18f60e8504498e0e4d71145a98404986a42f4a0d7b05758356c43661f08b0d4c20242e921f0906ad82d6c15d609eb052399aa6108e46a9be5482bb2f5531ff10ff183be417f20a9f0bf78393c15a64148be54c93f410255ca98ff88398412c20d6106848385c192e1fe704738205c82820ad3173c8f9e2c1530809042d8316c14b60e5b0575827ac17d61feb06758356c13b60e3b0f9d82aec17760efb0f8385d1c2f8e09270b8d85f6c2e760c7b074382f1c144e177b04a387fec3e12350305ac886cc1a4a0aed140587eb455ea0c853148836dcd4515a2987228358ad4530af505ac92f24b792542910d9508a6c1020a7905278273c1cde08913a00550a63fc617f9069282bb450161fad06b687c1419b22ab92be49ea44e7925dc904bc829e42e5d57c9848f82a7cce9209790f9756f2611be0ad3127f52f261a8a3af4b9e4d9e242ff20d2533a495724bb930aed14058abd4190a6080aae4c2b4ca3920aed14058abd41126) (ReplayFast.packedGroup 6 0xa2507128baa414d60e6b04b5835ac16d61fd30419830cc14660e330499821cc19e617f3061585cac1d560d7304858212c2e960dcb06f98292c3f9608f30fd987c3c161e6c34a11ac24a4f86b28a13d92570d611220cb4b61ac343c3f1e0b8f0b878213c1b2e0b970bb383a3c176e0b2d246a8b16415420a370494833e4e1aa0ce906078328415420a3721c495b541b02178131ea54f56cf4a0d5ab1eac7fc43f221fe90f888203c16121f8105c083a24ceaa0ead040e8323c2e860d5d3252820e41c461f59050785ce4160a6065070755b563fe21fff05e0821a418d20cdd05c08360412061f910f8882c241d120ed50756822d43eea1fad053682bb4773a646504a352356deaa70d5a06a8360411221f90a06ac7fc44b0221c106285bd5619d20c0f0bac88d64101d6755840485c741afa099d0bc196554778173558675837ac10360aeb05f58306c2e4e09a7066390494517a17e334ca9a952b2ab0beb34aac5d6c12760cbb04a38209c97921f08bf2ac216c11b64654b72ac243c90a94e558be2898a45d51565585ac82684ed49465586969f652f4ab1fd10578569561986090cb52ac20242eb6093b065d85dec188e082714bc951543e120d45157a5515610121709044291d12f0ab27110ff856156160e0b7516805215616b20ea11d3694e52c0ab0e2517548896414d55f958ff18204c1cfa177d04898214c5d0a1f1306928330c3f254b95924288f22e72b438932e254e563eca0c54b1caca02c3e11439585be85c0afb2b48650bf85765619f25b24b6cad0e24ee094d958400836842f420e80b2cac2f8cd32a17e2bccac2f8cc32a17e2b4cac37b410260ba30fd19d892c32b0ded040983b0c19866e95858e8368c3e25769586f68231c114e0be30bf187e8c43016a958ff8826cc14e60b0904d883522852b081304f68291c1c8e0aeb04f582a9c2f4e1f1305428330c60ce3bc0a44ac5fecda4a1f0ea84ac202410261f0906588236c18360da70f898330c101967158b938329c15d60c1b06758356c12b63d82a98ac5f4c131d631590ef8a002862b0cc52bf2836943e4a73d904048204c9fca0ed9310a928541ade086d1cef8388ce5ca1f09125982fac134e1f1305618378c2e4e0ca705758306c12b643d8a50ac2a3c10da0aa31cef588561bda0813135b8877c4ea61f1305f882b0c10b60c5b04ad82bac13d60c1b055d836ec194e0ad90bf18849c68f20e38a7f2c383c10f20a0eabf2d1f9410f20e0ea3f2dd3942e5e7de532e2823bc500221df06b78c7144e4d7de586f68204c2fa646e5071188b4c10da0d6f135b8877c4ea61fa30f8982fc4163a1f0505618216c18b6095b0575827ac18366564a372c2024e5ca1f09125982facb68972e584098356c11b60aeb060d85c9c1b4e68d106f15d39614f25a6532e282c0c2e561fd30fc594394115e40e4a872dfd947c9e40e5a4b28283afecb0ded040987eb410da0a8f135b8877c4ea67ba50f8982fc44ca61f0505618216c18b6095b0fd182bac13d60c1b058e9959615760dbb065382b644c4a17e2a4b2d799445a61fad043682a3c4ea63578af32c388c567a0aa3122e85c74151e7da513295e99614ea5b24ad32c5f4c50021faf05538269c1b4e0aeb05f58306c10b60deb046d95196d0ca17f0b232c2fac15624ea4bc32c7fc414926188b432c938c1011486584048e6541a621f08b032c2914bbb217a505f88e2842ef54fa5968082fac14b65724b3d2c2bac6fe547a58fe482dc2f74b27dd12bc9bd12d74b0943047152e9614b67724b9d2c221c130e0af5070650e963f820ac8bed2c37b443be26b713a99fa24163a438904988b51c14c60b250bf8839b410b6095b05758306c10ce0ca712b453a9614b60bf0bb52c2a5cf54a6aa5061292c92f54b17710412823c2d54b3751065952a961bda4325040d8a2f41836086317cc572961002080916de8ccf4517a48a4b252c940c1002080916ae89c0c914b0beb05f885fc42eb60d310b9887c242f620e80a792c2a541d017725a19295c962fe20d31142a51c96824a17e2bd92d0c94b64b2d5918509b492964b0e251754829ac44a223c4a192c200417421fa107405b496118e08a722925d496614208c6aa92c7f4c11663498a292c37b4824a333d0bf185d543eaa1fdd072e82c72824b2a9906f65f8961bda0813043185e8cec4b0b1d046187c4acc4b0a37063c8383af44b1fc90550833c2d44b08091bca8b40417d60deb06cd8296c164e17f105f88a154f38a080104048204c6ee66bc5043889de43f621f49065883bb42e820e4704f5831ecb78a0d130bc98849c16c55bc5944a83a12d78b0809040987c241ab60b5b0575827ac148e0847077682e341ca61f6cb2e2ddc142f6a69c4bce2c5e945c723484b4e2dbb14109d49c58ff885cac3e561fd30419826cc18e63528b762c2b4ce68a46c506db933149e8946c5840489f749c0a6f44b562c7f8c2e561f2b0fe9820cc14d61f6b048985df451fd4cc5854785d343e1d54c58fef85d3418fd44c585ef85d343f7d58c586ad85d6c15d60beb042d85fc43e621731128085cbade8b2281040053d162f1e1f0f05878243cf6894745be5485e92f68b0b5925a256d1650161f0510d952d161b2e3142b9a2c7f8c1b2e79450f818220c3fbe0dbf162787d8c10d60a3306c58eae2f28b658506db82d64a289494586e082f04197151458ff18243c888a6bc13a228219418ca0e5f04cf87e7c10be1f95193c82a2c1b1617030fe9828cc14d6086b04f183b8c19263204ba22d2284560e2b5d1842511161002080936c282bac10b617f105f88274410e20a710f8485d6c17d60deb074082cc4c70a086507328267c3f3e08af04668d0aac70b3c4f18a1832bc17be7f10b6c2c20241ab609db2b4287c22cb0b1fc504bc829e41b6e090f058782024f10a0beb0bad8376c3e12568535e0886743e1d56858400837b410e2096d05f88994c10b60aeb077d87c1c1b0e0927067a87e343fba6485069082652c90b0ac910a0968a2f10b080106f58296c2fe20bf127829af0414e2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2525ca5c0769fda0b37053a85cdcc16a2c591754897a29fdb3be91bb68215418a20b1511d0824cab7db1fc90487977b297db08ab0555830cc1c660cb30f999aeb2bbdb1ff13dd687f4c13660a6b175482c0c15562a71071982c243e662d68a8f6c37bcdcaa17eea0f6c7fc43fc609f91fac5bbb6176e090f31765dbb6118e08a7239259bb610020ded04318318c163a0e5d04aa828841b2962ed86cb9f3b285db0c752b2a5f3b6e6da1fc50612828dc1af20c79073c99db42f1e170f04278363cbeda0a0f0f878383c614267f4afb6c31d44bd22981180c5ddb617d608a73db659db6194209a136b65edb62fc60be304e182b0c42d1736d8bc78363cbada0a36a1b6c31d44fd17d6d91e48b162badb0aa132b65b5b6eada27a926165d5b6e79a084eaab6c2b4cb899656d85ac93eb43f92516d04275a5b63fe20b090bda8a602a2db1ff105698cb244fc2754d0578833c41482084106e89beb43fa609b305b982c2419d20a490bc8834cc166617330f99820cc18660a33071982bcc161609ab0fd587c2c155609e31ea28c9141a0a29451e285beb62f6a7baca7d6c7f24c65a170f21169ceb28f5b25e9162c5eeb6126608b335d6c314410820af0b9d6c303c2f6a59ad1754829ac8f9a1fd30507824ccc15a0c51058282b84101d59adae569af343e1e2d5927568223cf4aa7ead8659830cc16662c58a756c37b4ea4a2d01209282fac667a42ad06479da5413ca76750fee82552855b0c31355282bc2b95b0a0f305682c14101e2d0105f58231c114e48ad199687c3a915b333d2092984b42fc560adba928b404660a0beb04448229c60321f0f20928d1642fc617a504e182d146751732d84e182b0cdd29632db616908b4ea4a2d0105f58346c114e170f0607992d42eb24125199e8203c2fc617b53096c37b4e45a4a2d050799fd413860dc3058e8323c1aba1fa331a690e5477314a2da3e68a962e45b0aab071987ccc41d1422d8bda822445f420850b616def34f0594c2d8400837b412ca0d6506aa8367af05b2d0105f585fec2e1e6d25060787c3c2eb20c75180c8203c13c20c512ffa8234c4bd147cdb9ba829aaf79b38610b879cf32d79b0c75199652f361b6a7b34b9e6d6c943e1d53cd87388318c4526245d1329577365a020beb06f592e92eb9b0975168055736160a21b2b2e6dd6d42f4945cd86bc828daf39b2a0129ec5673619f20df0b4e6c81541d0149cd86f6839b41746178d05f1827745ab95ecd869885e22dd9b08551bb68bdb2ed9b374115508ef02cd9b08370f9682a5af59b0a850bc456b36148e2651072352b361b020b810fb8836c416120ead1e54573361b6a0b02b666ca714120e74cd9720827b2a99b083110e89233413c60a43156882072919b0bcb0fe587f4c186608b305d988b42be9b42950f845bd36101209ed1da88291c1a8e0aeb0ff58356c1d360d5105a882a447421634d87128baa4aa4a0a6aaea6c20b413d96d4d87408b8041235754d92e28278c1886737512625e5363fe20c43060285df41b260dad15915853610ea088ea0a6c7de4db2a280105538369c15d60c1b042d8236cbd697a4d98f08d262b49b0809040985d6c128e23810456823b2849b0a8f06a697136410a428cb626dfe3414e2087107408f7e43e120d5b05ad82bac13d6085b0bcd827ecdb7217f0bfc6cd8a417e15f8d84048204c195a0abf04f682794148e0e470575827ac2e8e090729c6cc0e45389638d865293632871b09ed052382bac2e8e61b4a6c6c2c3c171e178f05b38365c1b1e598d87478b4049aea752505f5904942ff661b5274657a3670720d793d4653a36109e0ad325469aa3470727a8da9ec8a804146d6a8d92429d232951b0d79064783334d91a428d84f18210c14862ff2b646c20c4154221d0ba46c28dc3f1e448cb246c250ce219448d91e482e3c111e0e8f16808a284410a0beb0fcd8296c1bf617fb046398c341d4a0b790fbc986d41c1e0a0f06478250ce21a0b02b186c200417e217f1192e8323ca21a280136dc83a044a020a71070782a3c1a9a2b38b886dbad48b69510d90ef82a3c1a9a3e78bf06c7f4c1866172b0fe58af141605560d84998be843fa60bcb15e256836176628c11cb08af12e41b17d329fa947d2c41b28c111e45083612660b330f998be843fa60c33071982e2c3f160a6b069582aac11aa5c3517548340c16ba0b7d0f9e57fd63fc609331fb487f4c3efa3104b3fac37b4118e08a7199e9049410c622990bf154fd61012081304568305c1dae0ef7062f835fc2efe093f045b829d419f208ed0523943d4128d51f5a0fa987d612520a36a0fad6bd410020809056883b443eae0e97053a833e456b20df0ad7ac5d9c2e1e4cf50f9f83adc14ea0cf91fca8229c17d63e00a67ac2e3c176e48f5049b85cdc14ea752520929edd291eb0cf9068797dd2a1eb0aeb05f5833ac864a6d74afbadf0d4deeb0a75044753dd63fe21fcb061982ecc53020b08bdbac24dc156e0c3731ba85cdae6eb1fd304599e952c6eb4d752c5a828dafaeb28e90f87575d6640a0ce2b6bac5fecda494d75853a9d4945a0228a105f585fec85695975840985f8c17c60cc31694545d6101208130736825b43e261f0906618fb12eceb0ded04099d1d42fc60be307618330c163a21690ba387d1c15d609eb05238349c4b2a0aecba3ac37b42e4e1f270575827ac3e0e1747074382bd4163a0ec3203ac205410197fb58400837b45a0228a13a9282fac1d0217fb044385e1c1442095504f283794191e0cf5058e82d344d0e0a8ea6dac2794101975b584098374c1da61f12a2dac7f8c2e5608ab0fe9830cc14d61fab3c1c586d613ca3039172e5fad616f23f12af5ac7de4a8c96eb58b9587cac11560cab0fe9820cc18660a3304d987fcc3f561f0b1a1e8238a856b080106f687d542eaa0de505f293c94163964b584008298419020c60ac5ad0c9414ea28a0a45ac20242eb66394a85ac7f4c125560b58ff8829ac16d61fd30719824cc3f660851062887c4443817b358fa98234c19a60ad3076285f14184a) (ReplayFast.packedGroup 6 0x1776a2e1c2edce386099f34e1c29d4b16a4f42b8e1d31f49d861fb9067c87c3cb16a63d921c153b0e3e1e0a752ee655b0e1bda08130fde831f42fbe0a75366652b0e12ea75cd306182facde9a0a5b065295c92d9870ea1335e5330e2f1e0d8f2a61c365c1d4256bca261c335c2e9a0836ac61d531417fd68c3a262827fa91870a9f0ba68207aa18740751de05830e12ea2ed926ca5fd0e109e090f05699e10a9e8727a921c65dd0e1002080926a192d0c15da096d2d2187c229687080907238251c13d60beb056d8296ce8864f82a6a1c200410120d410778834c43e12096d05768291c1c8e0aeb04f5833ac1b0e17a70740828843f821f8d2a218db043fea22a0ad21dd10c19b60adb076d82bac13d60beb06758316c130e644306f85d10e1a62769caa21c2214a0856443853882a34d399784386cb831d4490a23c907509ce0aa0870c851b605810e1012297904b687c24150a5ecca7c1ca7741be177838ff182b142f0a794d04895ee0e128e5d4cadc1c3334aad96b83ba6683a1a97072bc911125ce0e4bd25abca9c1c3a8489796383b4aa8202287070b952e8185e3cf3056d838b9582aac3fa60e3304d987ccc63bd798386c78243c3ffe0b5912908213cd13a0d9730a68223c490a78bd11e482a8445ca0a3722fe97334c8227b1d0b9582f341b9a0c0f0fe983bd41a1a0b732c41833a417d641dd352a8203ab107080106f6837ac14b60afb06fd85fec118e76ed199e85fc417e24125258183a042e420b55072e824529607080106f68320415820b550fee83652ba07176305ac98ff42f6a77fd056a8243c2f1e0d9706c788214490a7e0332019780c146d7e03b7019780e63c273fcb701c28dc98066d9505bc87de41c1e0a0f250183bd4b2f94a0386479ae9416461f232e1c82ab4180a6ac52e665300ef4fa5a7d21268323ac807080906d2832945db25dcd064790934ccfa7f8d05fd829c410e20aeb1efc8d602effb090f0bc78365c1b1e4bfd051b8921489194bfd8fe49cff64bd20aa12d5e58ff6136a0a75387e97bf4121e088f06c785e3c1b2e45fdae66986f42e561f2b0fe9820cc13660b73057988f24bdb95efd8ff185e3c111e46fd07098375cb5f946fd86cb8243cd5f95afd86c79abf6410a52fd0550912f2a5fb5ccd0b9587f4c136623c9327e828dc16f21f792c7e593f6cd7a0aa136ca828dab1fb0a0f070799234b2f970fd87528369450020aa704d38369c15d60beb060d8216c1bd608db06c78243c2f1e088f10428365cb99a66bd0550828dc829a7eb5232a8877c849a43b90757965f63fc61fff3208973341d9a172b045187f4c11c60a6b06218244c2f0a2726b33ec2004d89a0808bd3ec3a94c6295a7d87528a004154e09a706d382bac17d60c1b3f2a571f619aa09e529c6531f6cb7a1f5307528a0042fa60aa704d38369c15d60beb060d8216c11b617b50bc78365caf794fbd8fe499ef4160557bd86c79eef2cf7b0d79055092fb2f77b0b59048799af41942170f055082edc146e21df1f8991954109e0c8f29ec90932cb7b0b91394e835c42f1e17b50b8782edc837951bd853a8dca2c37b620d3d8e506f6b1ba0d8f05ac9cb741b2e58bd2b5ec243ccd7b52bd12f492e54b57b08510f888b814e57b09b334b654af61c4a2ea9053582dac3fa60e33049987ecc10a21f1134b6512f6c0aa78bda5ca91eb2b17b0ca10487902f4a5ba22e5056988212817b5f3d320e5fcf6a3ea084eaf9ed2f343fe25ccd0b9587cac19560aab0fe9820cc14660e3304d982dcc17960a6b057987fcc2f160a2b04d587dac3e161f3311e49ec7419d25edd39ca90e242ec61f0f060790774101e73552c1e83314138a6bdd0ff887f8c18120de105c085e043f0249c533aa836b456a60913042990c544e4e0a4529e682a3ab07b1ff138ee82fb456a67bdd0462836043f021f910f8882c241512090518ee87cd473bd7bdd8ff89cf74d7bb0b090f8890622e7bb1ff10404830241bc20b810bc0927141d5a0dad064785d0c10726b1d050796314cdba3752b8eec20742f021f8133aa507763fe276dd20a457b763fe2469d37aa9db76e8020a051dd459b761012085b05758356cab9a1f08a56ec23f4183172dd875093372a5bb0ca50fbc88b94121e0a0f056991a8299bb0d97048799d741c4a2ea91ff4829aab1bb0b59232e83284f2ba0d9704879f574deba0cf927ae5bd76eeba4f5dbf4e91572eebb7c350f8799d764bd25b5d11e490d72b6bb09b305d987f4c18660a8b0fe59bb3286bb3a6d13f45f5761c4a2ea9053587f4c12660a8b21b6915765142569cbcaec7f8c1b7a0e1306eb9a67412060bdf0b9582aacb16a1fd3071982cfc13661f333eb65197698ba1fb90652833e43ef20d8f212e82b4c45c9425d86cb8213c141e090f3f88531765db2090f3c2e551763e160a33065582c0af0bb599d06c78365cd73a679d3d9a88214c73a1f0f2ee68213c851a0c8ebbceda8941a4a3304b3cec223c3e1e638d2eca9b652d73b0825061282714fb3a639dbd9287c3a873b17811f995f676e72a1f0f3cce8223cf63a469d20a48a894b999799d856a96632b33b519d34cec7f8c1b7a0dd7194e546769f4a0ea114f68323afd3b084f05698c2b2dd3b1fb1072283ae2ed3b0911334e55a76864a1f0eb34ec22142f11469d840785d64181d5a9d84279e73470714a9d8fc282662e53b5f1d0fdc85e3c16b217b50ff19e2741b7a0cb7048199c743f924becbc4ec243c1b2e709cb44ed35d414ea409cb84ec28dc3f927f1cb04ed35d4813b752520925fc7615425decaf8edbbb4136a471d368e5dc761b9e089104cc59c7615420cb6a38ec2a84146d7b1d97d096c7611222c1ab58ec7fc43fc6092505c285e141612091306d69a162da3b0b590ff89a4743ea208d104848375c2fae76a4b48edc4742f1e521cb88ec7f8c1b7a0e13065b8240c3f92172b055587f4c1c6609b30f9992fb458b20c25320e8dc747ba1521da20e82094184a4c1d071b8e9b4e0394c1d848797db48f5a641db7ba87c3a883b5bed071b8e9b4e03a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x722d06815f02e1a1e0b8f07478203c47022c59049987ccc3fa60e3304d982dcc155608e925b98303cc706088915c087c4410122b810fc487c24110a17a504c28291452f20e0f0fd69aa5287e75f9506815f7ce3fe20891254e8870454b975f3a2f98af14cbe70aa123d6517cea3e60bcabcf9c3b142f8a0c2518ac907cae3e70ef328f9c7f4cc3e7093320f9c2a8458b17ef3b4398a3a2bde708fd05f093bcea5e66b730fe982f2c14d62bc51fb49ddccfce66373323954bce138a6b730fe982f2c578a439d23d6533ce10020ded04b28359418be0b5f0bcf946f41b3d48f386a69a9cae1e70b0905919e19481e7494514ac832e2bee708fd05f09c5cceee70c510bc0969cc16e60ce924b992b72d6e7172b068152dce112232c50bbe8340ac6e71ff10ff1823143f0a084505848244c13c21f7d38b987e4419320a1924b9c82241a0571738f99838cc15560d02a0b9c23f41a057e738ff883814140a0b090b8887e441bd217e91962969ce63a20d02b539c7f8c12864272b939c202410520a290f84509ce584a5d74be39c26ccfc1a0bb2b639c20043eaa175505608d172c8e7545d0492511ce3e224f74bc39c5e3cb0e7772336615a1ce17961fcb0fe9830cc12660bb311e494c8abf671fe305de823529f6721df135b99c54cb2967b3877a82d9c1a1e0b8f34d9969f41b6e0d8f048785e3c1b2e6c6335518223a9b67085b04ad82bac1836174705538329cf32969b3a5a9946cc68c27f42a8d9c204c2fa60cf9231992b0cbe66096d073690acc17d6175b076d8269c3f4e7b8328ba87c4c146a6042a159c200410120813052d8261c114e769522e987c4c1b4e0c1b046d87c241a620df105468208440aa6f62af99c204c15da0a4707238251c15d609eb05f58356c13b60aa7074382f1c2f4e08a73b4a9dd0ced9a65330f8982e8cf9a565338400820241bda0cc30fc98ef041bc650c31f62834942f3a0e8d0f8482b24b4aa1fc10b989bd8a8c6708010404837b410265ad328e99ef8c17d60deb04c38229ced2a6bd32de987c4c19860aed1de08291c1c8e179d0575827acb4aa0d5b04ed85e9c1a62173117fe8c19c3e126f63069290e92b7a70c032f495af4e101208130601825b48ba61f1305538369c15d60c1b06838236c16ea5f4ca2e9c37b419863bc106f185e74191a080ca8e9c204c9b2a0ceb06f58a28415d60beb05288336c2eb609a7302187c4ab5a70813068982e8c1cda42d311639365285a774933e69c200410120ded0bc38229ced2a49cd16ae8378c15ba09dd0ffa8293415da087104108291c1c8e6f630575827ac12820d5b1a2282b6c3e120d250bc452d4e1b6e55530752833e4d546605330a98d18498fa48c33eb15554eb2a67153054f9230c9ac5595386c79fe4cc2a671538be99aa8cfca5615385ff9630c9ac57e53abc9936542f420ceb0775837ac2fd60aeb04f582fac3fd6085b047d82a1c148e0ec70b93830ec117617bb0fe38349c2eb6093b04d38b40413760c87072882bd4b2c5605384ff9a30c9ac57f93b7c985f4cdb456f93b55182e44fac65793b6899764c100270e314bc83bc410420beb37b18221c130e0b4114985764e1002080904098300cb9260ef1041085d24dec60b4137498a5e417d609872d2a87c4cbd277f1305535ba4e18067f1306f687c1c2e8e0aa7043382bd4f7c60beb04c38229ce74a516330ca8d5a2b92754932ce68296ce9270beb3df15524e10020c030b9887cc4dec60c210fe09dc4c2e8a0ac904ed9fc4e15d60d07052382dd41dd9771384098a5e417d60ebb0fdd82c9c114e0cd9374e9744c19861f131a6082bb2ba27212717725b44e1002080904098300ce4260d6d066487d24f7c60beb052d83aec3f760b270453837c42e621f3137b18336418420eb915ca8330c3e264fe305535c84e10120ded04098300cb7c60b5307299ef8c17d61f9b052d8229c5aba0be306f1837741b862a8533f1837c41a621f0906ad93f8e15d60d0705238d702cfc708010410825c2f7c70c032c2a56f8e1002081333719278cb39a082137b182d04eec60cc30f8982a9c134e0aeb05f582a1c110e0af53ed15278e1026085b062d82bac13d61f07055383a1c15ea1f13066182832cdc7080906f6834c42e621f310f848356c2eb608db057582fac1836099b047d82a1c2e4e088706d3965d415ea50950bce82852e1c70809207194f543e1140e3869882bb465ca0df0b7b1c2004da9a0860bbb1c20041012081304a082d04e74a0beb0bad83b6c134e1f093d6687c4afac77563071f9ba8c117d4d638b9e931f2eac779630b9e9b95489866c62bcb1c20dcd8c55963bf3183bc4a2c60a1506065458e1bda0ec3263083832fcc7080906f68300cb39a0d310f8482bb4916a597506648abd41ada0cc307748200c424e080d0bce9a18ad8c75383147482f2c3f961fd30619824cc17665da2b431c2024180617a106d082af4142a0be30bf182d8c1b860cd93ed1967341a621f090576827b41c8a6e9d04648394418b20b68bed1c3bc418195da387509f5b2db4769a32d3e82be414ae0b1f044f83a7c2e7a6cc2b4d1c32841a1e2161263e9230c898658c3346199af2dd47173d0ba6931f2ed4708132d3e87c4c134e0beb06f595a72d54763230fc785d9cc94609bd048b82f5c17ee0d1f04af83bfcee4656c2b251c5c3cb14544a3853a89ea412a958a3a85182edc1d1e40230f875428e161e0b6706db8243c1b1e178f06cb9dc8e51d2572385e587f2c3fa60c33049982ecc47920ea12991d12c49ee9632384048204c16ce462304568305c15ae0ef7060f8317c12fe0d7f05bf85dfc15da0a4704a382bac17d60ceb0bfd9588cd98609deab11c29d4864a5f8ca311c2004101274230bb087d8414ce0ae7068b87c5cd9860be704f2829d464417423ade182be414ae0b7704f782c7c2e3e089f064f9008cd9860beea011c29d413da0a4704a382bac17d60ceb0ba385fec864a61b4ade1d330cad8653c30b879d70aa7870ded040983a0c1b06083f26da829d4d70575c3a2e1834a4d386) (ReplayFast.packedGroup 6 0x9872c65968ac151d57db84999576acfb70d7923edc28dcb16a088eadedc21d4161e4bdba25e8af143f9678eb192c50f6e176e0db732ed82c3c109e75dba3d587c3aabb7447304285976e172a505b24ad95b6c3f4a09e704ab82bbc1abe1f5f0be7933cc19be0959043a97d6aadb71ff10ff182d64109e54db04fc82fe419de091f0f8f838dce72a2bc50be5820cc13e6771caa6dc363c18020b0f0bc78365c181e0a3739ca828f49aea088f30a697d6eac1a5a0d11e496c72eeb71fe305b985dcc3ee608f30fe9820cc18660a330b95827cc3f960d6b0681982ac5d394d5b856288f24aab70db30bd9820cc146609f304798e88292b7084f0569835e416ce0b590fe49996c3f4a0d5f0faf94e6c99e5665bb42d82c3c3fc64f0b051e935d4f0b617bd06eb838bc167e0875128c82aac1c6671f334cd87cccfbe5785b8bc79616ea736088eb42dc33bc123e1f1f202d5416e1132090f2bcd5016e1af21fc92785907b4578a3da10b8555e6ebb361fa506af87d7c99e60cdf05699f66ca7370b59043a87f24ebe57d9ba34d834dabb370d8f2b4d85e3ccb360a36aacdd48ac111d659b85ac87f242f6a0b0f30cd5a66ea3e609b2a4cdc7fc413663ba9354a5866e9d3645f33cf98213c578a612aa74dc223c14ea522aab4dc35c42f1e5a9aa34dc363cb5357a9ba03c92daab537446b0fc782edc2e1e68eb39ca828f41b6e17b5058799eac9aea080906cb82d6416ce641b0b84822243fe2084f044782b4c578a0bcb0be587f2c10561fd30419830cc146609330bf982eac1ae6090b05d9825ac17e623c905848b164bde6080f04429706c191e6e1b05479a95417d60a5b2d4e85fc491e6093105075b86e3fc6081310ef998042f4a0985052282d141c1e53d90f899e194112609130591903cab8370d3131a08877c856208e1173d5906e109e0d97044782b4c578a0bcb0be587f2c10561fd30419830cc146609330bf985c2c1756176b06b98242c1766096b05f988f2458b25ef304079ebac10026383064782fac1bd60a5b2d4e85fc417e20ab1237582a3c91e60a0f0fac82cc454020e8107078270411464baaa375d862c10017aeba1758e0e4d5d70a0f077085e04170274eb173d50bae10121f31058285fc443662798ba75c2014124a0dd93bc18ad12f1d70c3305d988f22d1d74b6b06db9ddac161e7f6b04da9de72fed71f0f05ac82d9c1b2e7872bbb5c20242e1243892568826d416ce0d97202552dae101242353d32929acbad617092e98575ae1012526b2e52979ac2fe20bf1273585ec43e12175b046d82fac183608c73b768369cc3295e6b842d944ac9b654e6b840085cc41d020ceb39aa82bac10b67c9905f8529ae4d6e412527d9549aec7060beb06f58296c118e58830bf882fc4824a7c8b17fe511ae1b6e1f8f27d5826d45a0228a105f58296c2ff66fab05db8bd92df570bb5261653eae176e170f203c9112acf57216139ca51eae172a43aabdd5c2024131208b0b5d5c2d64b0e54bab94ac8be72e7570d7115ce8c864a95543ab856985cf41b6e178f06c79e6ac3ffe098f0747926aaf3570acd05ac831d4ee1549ab8f8793aac12520e67054b838dc16b26eab863a9b30a9d570d0f05ac828dc2ece0b970fc782d9c121e170f05da9f2ac1c9a0bb720c55f2ae171e4c7d06968c7b41d4227ecaa55c7fc43ea208d121765e2ae17c208fd2a255a2ae2eb60beb3855c283ccfea0e0eb055ce0041a06175d0f8e82072de570aa1314553cae3fe21fe304d9829ac15420b09048982f44fa560d030555838cc3e6672bcbe95c7c742efa5b8b05d882dc47d4272bcb295c2a84cd79452b8bad85dec134e727332e6524ae19fa089d1e0c544ae7cba4124b095c21d43f9265f2bf15cc7843e9a09b30fe982eac13c60ee3069185c8c50895a2b8fa682a84919a0dd1124c548ae1a1e422ab115c2b4ceb95422ba21587d4c174a17d312909d72c1d1e0a3d26ba510aeb0560aa52015560aeb7960e8f26ba85d8c15a60a3d3ae5500aeb49a4bcb05f585d8c15a675cb06f585fec118e0a3d215a56f2e1d1e609d042752f2eb49a0beb36ba8213ac7970ccd15e282f2c3fa608b305508d262eb970e8f0587836dc121e170f2ce5d872c3f720d7905db8343cbd1561cb8bc78343cdd957ecb8fa682a84a2d96ecb85ac82edc95960b9705b38363c1b2e5e4b20a59752a95970ca105b38363c3fe278cb0ba887d4411a217b5355291e94152e44cb849494a2af19717b5335e5632e1002080906f68204c13da2e5d052396b3415d6094106ad82a9c1d0208210510825541b3a2a3104b6839b43e121f1304c482e4c12195d4bb94582e9447025a4d06ad87d6c17d60aeb0ff585fec118e0e070503971f4191d414b855083334a9995e4b8bb39392adc9709e5069a5392e2f6a170f335e83284146e092905db9ca2ad497432539455292e2f6a73fcb925c5cb4146d524b85e288f24136617b30fe9828cc19e608f31ae25512e11226d8306815112e1b2e704b33c55612e103a1f3d285a82f2ae0970b670bc78243c80970b593fc5c7c3c167a093d06c782c3cae46081cb3c5c2d9c16b2498abdc5c26c457015b8b8ff887ffc13660b8b0fc58272c17965fb3040e82d74196a08b50f88829b41612696d0bc28201462b1498b86c785e3ca9861f0eb0c5c29c443f9418b863a99ecc409d5e8b851b8200412525a8b05d087e842ece0b97125056a2e2ece0b972545cc284bd19728bae81931f2a51728a1219258a2e3f923498a145c8e04f9170d5b0bad8236c15d60beb060d85c9c118e0da732ca5622e10020e2911c08356c6562233105758370c1a82099b045853c2e87064c7cbb85c2b4c2e7a4fbcb385c5e3cf615470bbbb69b42af617410b1754825ac18661fcb147499af2c6171ff1058482924108247a4b685d69345a014d0ba885997cc147a0be30b938229c15d60beb06ad85decdc15510bb20e8268482177ef339fe5f82e134a09ecaf05c2a84c4156e0b85509882cf816469d162c824cc3e661fd3071982dcc155608e925b95882e11fa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b17843a9d7cca40d7317842785f4cf34d6317bb0b87ee43f8a08250612839e418f20d790b8785e3c1d1e0d0f042785f4cf34e09b5053a9385c990e469d2f058223a9c2f68ab11c05d85e2e1e178f06879579c1b1e0e8f05ac9d79c9fce0ec905d282a944702175b046d82fac183608c706d39805c109e68a731c39dbb4667a7e252bb35805e2ec6539b30cd8223c136a402aa7f3c7f24d7ce176329cd9866c111e09b529155af9e109e17d3344e85ed4111e5e0b234e993ec2ef208f92e935d79e15a65666aaf3c3284c3ce0e5906d2832943f920e8f06c79c59ce1cd61e786c782d641d1e1fc9287382e94154a238106ad87d6c15d61feb07038281ce1ce1763056994e6c111e0a75311598f2c578a0c8f066a82f2c2f6a6e4b0fe98238472d170e7a0138213aa1cf7167042785f4cd90e1779047c8283cf6ce576784da829d4ba4e088ebdb3dad9c10ea5d26b5b3c223c5a027525145082fac824a0d9b0bfd8261c8b0e0c8f061885ed4bb0e404723d282ac413027fb4b8b3c2b4ca736088f053a9bb2c578a0bcb0fe985ed4afb556678fa983b142f8a0c2507128baa462b20a6b04b5835ac16d61fd30619828cc1c6608b3067987f2c11e61fb3042782e3c3f1e6ba720339819e2f6a652aa033dacec45ca0a370b8787c3cf34e092904da9fcf4c90e61bd37aa5ae9e1406170f3eba9d69c45ca0a3704949fcf4c90e5bfb39135d69e15420c5104288a604c61579a78bb39a29cf90e0b670487836dcad4e0d9737539811c3e1d6ea7863a8363c161e6baaab53c35c43f924aa706cb8363c161e4326a553c7c3c5ab20d9706c79d29c19426d2505f58251cfc1574a7b25382facda1564a7b6ba9009c1cf20c7938555a29e1d92092911c09693411b60beb060d8369c121e0db705b382c3c1b2e0d8f051b90c9c3e1e7887244a9fe1ccc4a4026a193c31d41342670aae93c7fc4141e0a3707078363c1b2e1fc932959e7ccd33661f30fe982a8458b25d870b99828cc3e167a27049287f44100a2d9123d25e89e170a178527955a89e9e166c072d8e5c89e8d3a46fb05f0823f4bee64e55175485e04c169742787129e2ac9ab56427865085d9c3ffe53151dc197d1c1ae20db706879009e3f925cc7058785ed48b8e23812d268236c17d60c1b04638229c667a76ed06d390494f70e65953d9d8323c151e0a0f05a6830c4808d45c7a8c38b564b18e088f36859d49417d6412506fd8229c667a76ed2cfd914eccdda0c8f05478383c169a0bb13d12832cc18660b33107494aec8d395cc784da829d414aa0e5538639461c161e088f2c63de7cca40e620b234e5c31eab0e588b044782a3ca1f60c8eafa3c36dc161e0d0f30fa9921cc08e09b5072a99af4a3ea63470712982d45d516347a123828dc864a5f870675837ac103628bd0707982d458b20aeb05f58306c12660d330b9985c9c134e0cc70fe9820cc146617e33d9d826cc3ed61f0b0bc18283cd63a1ff9360391a72848f0ec9056282f144792648704d985ecc3fa60a330679823ccc08e09b528fa98a1cdea96047b2c3828da808f17b536c35fe1e118e7e86afc3d0c94dd0e0deb0b92822941b4a0beb22955ee1e154a23813b768ccf411b6224930ca58e1e11f276ed3d9d8ccf2bb0f758704595b61ef75a0af13ac3c7f4c81755587855290a2acb0f0cf9211a5161e100209e504f69632cb59a633b16b85461ebc7617630bc79f21afd0f76ed3f128ccf2dd0f0813219292a9419d60deb145e82bac17d617a30b938269c6e761f12b143c2244f156555abe43c36dc161e6c8785ac9321e121e170f05db9921ed67617b52c435e21e19424894ac43c7c3c16ce0d97230382094184a0cc530838363ca60e78ab044896c1c133208e93bad986f2b60f0ef30fe9824cc83122c58a983d2bec18f20e7904098303c1c1e0a0f33fa8291417d6177b04d38b4042f4a1f050f8985e8c9a156107b906831e41cf24a4b051e8223c1c1e0a0f053a91c2a8c0f79fb30038363ca40e1fc9055094aeaa40f1fc93cf9984acbc1641f33603c24cc3e661fd3071982dcc155608e91cac9612c1a06175d0bbe89412c00f51f506c796fec1c4a0ac511e4826cc3fa6172b20b982244aab55bfb8448986f4abf6775b3c5596c7411d209330f9987f4c1c660aab25b9557ee1d8a17c518ac8b06af3f70d8f30fd567ee1bda0ec304f282c743fba44a2b0fdd6bec3f9251f5237d8303c146e469b21929cd54101d46fb847e82f84a4955afbb27d947d495f774fb06508303c146e432539aa8203cc16a2ea92fb95d3ee181e7a9b051b593ee1542652b051e941ec8be679f33105983eaa1f70b4d3b9d583ee1bda2c5934cd982d412660d33059985ccc3e661fd30419830cc14660e33070587dac19661f0b05558303c101e627b219d8383cf4f60beb04639dbb4667a1783071187e8cd63a0b1d046285c741386081d050785d74100a7b8b065c5e9ee52f263830fd6839b41112573b1742589ee151e6dbb0647921ec17d676ed199e8370c19860ec30507885a4ce760e0ea43dc269c3f4e43f2a83dd36ec12660b330fe9830cc13660cb30447966ec14ea7525067882bc45a022d593c2a82fac151e08a73b76914ec66796dbb85a698a2a9b7708510f889caf43fa608b33dd6966ee111e689d053a9d4945a022d5905f5837ec114e76ed199e914eccdda0a8f070782d3417620c8f23d2827445ae152bba1168224410a209330f99908343fa60e3305b983bcc14d60aab047483a645d52175d068187c74b09540bb8659830cc166608510f889caf2ee777ead379555cee130a499ab39dc2ec43fa247a4bd9dc37b4e65a0812b59dc2ed41b1e0b6706cb9aeaac6770d413dd550cee18c60a45199e82fac2ef6094704d388d74c705453b86f6996543f460aa7058e82bac1cba0a4704aa826341dd95e3ba1ed83284176e090f042782b4c1b6e178f06c7948ece4754a3b85ac96f6ae4770b0f3aed548ee172a0b590b8782d9c1b2e5bdb33ed82c3c8fb61fc90447829d4b39628a116808af14c7960c8f05f5827942ff6) (ReplayFast.packedGroup 5 0xe4d30bb8247c14120def23d582a7c16b20c750416824b43e5a51ed040f87fbc1c6e0ad5175c8eee43f9209a1167483a2c13160d8b0419830cc1466094b056582cac16660ab336dd8309410623cad3f3b585de16b276770f875f9de2e060c5106208ffb492557677a3d59e9dc1c2e0c7534ce5e9ded4ee0b67313b5a9de3fe21f5104689ceaccd996277842787cb4146e1fc921935b1de936e208505cb9fedc171e1767383b85dfc13be487785969b8dae0ef40772b9b87e3cec6d407787269d2daff6f7bb705f385f7c107e09df061f9b8dcd36e49aabddbc213ccb6e6db73edb835fc2efe08b70b969b8dafb6f6f370726992dadb6f0b17044b8259c2e5a5336b2dbda6dc2ece1f8f05c79b8dad36f0e4d2a5b526de15a617c50612838945d520a6b0fe9822cc109e0b970ff89f2dc17ce6cb70726820b44352092d076f82b7c959a7a4cbe5bc2cb42ece6cb7ab9b93cdcebcd74b7b095992daa96f0d79305b592def16e58b704275e2dedcaa21a8ac5bd1eac93564b830b9691734851960b7adc183b8c788a2b5d1de25bcde171e5b36a79bc35fc2efe6e36ab9bc7ffc1c3e171f064f9acdab66f1f8f299b5acde14ae0d7707779b8daa66f0b9705ac8243c3fc61fff3c9b85fb43fda0a130f8b904dc19fd793786db85d9c16ce0b0f06c78365cdc6e3b82a09bc365c2f1e0b67371bc3a3c9c6f0d0f3b1bdd79cacae09b50f87829d4dbae1fb9041283314afae084f04bc829e4e86e088f3beb90a5ae86f45cd0494978ec50020aa704d38369c15d60beb060d8216c1bd608db219297ad47e26172ebbebd5834b63957d78be99775c1ae2092928c3947d48bfa72273c5582244eeb65b071d105775ef4ae0a36b6ebdbb5c2ec617d33ceb835c4e92e7616bcebc28dc12520cf928c39909c111e72273c5582244e84e6a26b76bc213cb5ae0ec90494828dc111e6b173b0b56b5e9eae585b051b8223c97b60ca127858af1417961fcb041587f4c18660a330bf985c2c2ed60bb304b582fcc47925bfb214b8303ca0b61f79357553d5e17a609d3140082a9c134e0da7057582fac1836085b06f58236cb0b66d573525828dadaaf2bc505e587f2c10560a370fe9830cc146676a32b4e97ad4f4fa17f305d5825ac17e60c8f0507923cc151d5657ad2b835c43e1e7a57ba4b98c5ab4af61f5312b87c3cab3644cb051b5895ec52e17630f87828dc9b2e1fb905bc87de41c1e0a0f0ff887f8c10ea5f5b294b93c2c578a0bcb0be587f2c3fa608330619824cc2e16176b06b98242c1766096b11e49de0c58b2260104928244c100a70f2a6cbc21d4cb2e0ca1251d5965e51427297051e8af1417961fcb0fe9830cc12660bb311e496c74181e42972bcd8a004154e0aeb042d82fec2fe26c7305f85ca5e95166a4aa94bc328497b5629791729cc5a852f469d047e82f848df67c7327795d25e1a1e0d8f0bc783a3cebce1fc9378b9ac5c111e0a7529159cc5c19420d7938b35bc5e3f726b170447829d4a4560ca138b385ed4a575)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x510f858791eac171e1f0f05cb9903c9c1f0d7907478363c1b6e3b8305b387e3cbdee540f0fe5830cc176631e120079503cc7963c452d158ef12a81f2bc520075903e2ece0b970fc782e3c161e3b830b879c92cdc6d600f843a953da801f0d792d7b5ffde3f1e170f243b5bfdecbee0b952afb91fdc2ea26eaaa3fbc7fc43ffe4cf70fa88234414ae0ad704eb82f5c3fae6a7739d5931f412520a96aafbc3404c9ed65f785b38365c176e6ef70fc782e5c2e1e0b8f0fff8213c90ee098eaf7bc5c3cdc6d6ef78fff8377c1b3e17df04ef82d5c107e74f6ad7bc2b4c8f563b83267b87e3c2e1e4e370fe682a3cfc567ecaa67bd93dc3e1d74f7bc7b938daa9ef2441363b593de18ea0b6735d55e3de3fe2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x688f0ba88319c132e788f3e8782d5af11f0b9530339903ad11f0db706f68204c3ffe430f070e85c4c122e0bd7047f99c3cfa1e17deb387c2e54c01e6b0f059692c3ad61f730f2587d443c1bfd730f8be985ed4ca5651f4a187d743c77057d0f863a9aeaaba1f0d97348782d9cca1e0c752c395943ebdee6ef73ffb9443c2ffd690f872682d9cdfee) (ReplayFast.packedGroup 1 0x243c16b20bb705c787e3c172e3b830bb3836dc2f1e0b6706c79aa3c172a0d9705879723c176a7f8ab547c365c2e1e1f0f0587921dcc81e4e0f04275723e2ece))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| neg 2 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 2 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 2 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b1 : f 1 = true) (b2 : f 2 = true) (b8 : f 8 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 5, 17, 40, 65, 79, 90, 99, 110, 113, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 1 ||| neg 2 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 5 ||| 2 ^ 17 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 220).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h5, h17, h40, h65, h79, h90, h99, h110, h113, h168, h193, h206, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

end Packed33Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b1 b2 b8 b20 b32 b39 b45 b49 b55 b56 b84 b96 b103 b110


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6a602a6865341298029a1ffd839301934149a0ffc024dc1898109a1f8d03c60dc6c0ff8171a038d0dfe0ec6f06c602c68663413183d1a0e8d81a302a34051a1c8c0c8dc0918111a008d0f860786c0e18361a0bfd05860186f80ff034343c1a0e0c060d0efec1bf8341a05fd05060106e1c0c0c0d02068203000361ff40ff50dfa82fd077d7837d017d433fa09f401f504fec3de81dea06f50d7a057ae1cf40cf5047a803d07dd607741b7505ba875d035d7e0574197504ba805d079d41ceb033a0d3a829d404e808eb821d001d43f6a0fb401fd81ed036d40b6a19b409b5e01b40eb50f7e81ad06ad41dfb0e5a065a812d41168016b87cd03cd40e6a1b340b3580cd074d41a6a05340935f009a0f1a838d40c68346a0a3581bf070d4186a04341afdc1068006a0afd0fea017ec1fa839fa07d50dea05eaf01ea0eea8175433a819fb00ea0f6a83b540da835ab82b500b5439aa04fc0cd581350235401aa0f5408fdfc01f80eaa1b5505aa0fbe80d561d540f7d06aa81550655700aa0f2a81df41ca834ab052a012a86df438a816fbc06f808aa1d7d042a06be801561f940f9503ca86e5015f701ca0eca865f412f802fb0f3e073e819f434f814fbe027c1c7d063e811f021f400fb0fde07de81ef43778177b80ef076f41b7a05bc19bd816502654032a0e940695e1a940a9504de872503254092b044a00de802543d781d7b81af01c54362a0b140315874506af4157a0d140515f824507854057a1cbc0cbd025ec1c28117a06150d0a050ae021400bd0e0a830501056081400150ff283f901f9786f902f9407ca1de40de502f2c33c813ca01e50f720772e1f3c06e50d7282b903cf602e41ce50672813902397c01c83eca0f6503b20db282d9603641d6506b281590659704b200b2879941cc80ccb0d32053281cf404c838cbc18c808ca086500320fd2c1f480f4a1ba505d201d2e1da40da502d286cf0669609a401a5059e87a903a97f86a902a94054a1ca40ca5019ec09483a7a08a500520f92e0d3c0f25039286c9014f6093c0b250192874903497814902494024a1e240e250312c3448144a013d01120f1ee1c240c2502128209000961fc40fc503e286f102f17c07883b8a0dc502e20ce2807161ec40ec50362838f06b1705620162873141988118b031e006287d141e880e8bc3688168a03450ea206a281516194409450d1e828f005170f220722819143488148b01220e22831140888108bf00220fc283e1404780f0a1b8580e1076141b0a05841985c3878030a0c3d0f420742c3508150a02850e420642f024204428021408783e0a0f0581c1020f4360a0b040305c3a081a0a003d02820482c02083c0a0e050fee07eef818106814140a02041c050602c08080fba08050dee0002e0bdc03dd0ffc83fe0777607f81bf905fc80fe077e7837e017e433f209f80ddd807e07be41df206f81af9c15f039f205dd067c027cc33b813ba01dd0f6e047cfe00f81f7907bc81de02de406f30ebc06bc815e432f01dbb825e01b7435ba0adc02dd8737029e404f21c780c79e04780879003c87ee03ee40f730ddc05dc80ee43b701b73816e066e4137201b81eb983ae0337409ba08dc06b9f0d5c006e82ae4057039720cb9812e022e43eba00b81f39c1e701eba073903ae0daec167006721d3905ae01aef029c0eae824e402703c73071c031c835740ab832bb8257068e4147202381c39830e010e402ba1e5c0e5df8197020e400721fd807d90decc17b007b21dd906ec02ece19d809d90d2e807607b660ed806d90d6c82b600b6787360336409b208d800d90facc1eb00eb21b5905ac01ace1d580d5902ac8656025660a5c025d00ac839607177c0cb034b20a59012c0e2c83166045800590fcc83e601e670dcc05cc80e643b301b3302cc0ccc8266418b808bbc3d301d3206990d4c054cc053039320c99042e002ee04980899004c87c603c6607181b19058c80c603467fc123002321e19070c030c868660a181f9d010c870603067020c040c800643fd01fd303f40df482fa407d03bd3c1bd00bd219e904f400f483e761ee80ee9037486ba01e7701740e74833a409d011d300740fb483da40ed036d3e0b6803690eb486e7035a40ad305ce01ce825a402d01cd3819a076741b3a059c199d8267029a404d2019c1e9de0e9c069d0234821a001a43f530d4e07d481ea43750153b82ea00ea43b520da805a9866a026a40352029c1c9df87aa03aa40d521aa80c9d0554c055039520ca90254024ee08a800a90f9483ca01ca61b280b290194874a034a7814a024a41c5206281a290514c113804521c29004e0614e04280829001487f203f2607c81bc905e480f207727c1b900b9209c900e40f6487c760ec80f1d038e81b206b2705640164873241990099304640d8e82c743e900e93c3690063a0b4901a40ea4c1a900a921d1d0ca404a4e0d1c01490f2483920192602480c490224821201477f00240fc483e240f10123a011d87870387417120388061dc3b101b1205890cc404c4c343803121e890d44050ef05440144808743910191204898222002243e120f080709c06103a121c1d060e020ec1a10103a001d0ff607f6f81fb06fb417da050803ed0484c02103c120e0903040d04e0a0802090ef68302010260dec0809000487fc017b7867b03fc40fe209ec1bf182fc00fc43be20df001edc0be033e209f100f80f78c3dd81de206f107760376fc35e015e202f10e780678813c600f01f7107b886dc02dc701b80eb8835c435d80ae30cb80576825c402e03ce3c1ce005da06710d380538809c61c700c710238821c001c70e760fd883ec40f60376305d801d8876c41b600b63e0cec19b104d8806c07ac41d6303580d5882ac405603963832c012c4116200b01f3183cc01cc436620b300331e1d300d310298824c004c61e3006310d18828c008c70e180276830c40860106300180fe883f440fa037a3fc17a007a21dd106e804768174619d009d100e887b4003b70fb607b681db436d816db01b60eb681b4435a015a3c05a039a20cd102680468803461f500f5106b6815b065b703a80da882d4406a03aa304b600b68654412a002a3e1e500e51032886940294404a30f360e288314408a010a387e403e440f221b900b9180e4039b40cda1d900d91e0590199104c8869b07a441d230d48054880a44392009238224002443e220a6c071186c4009b416221c6c0c6df811b00c443a22086c0d110036c0a203f5a091100880f08e0e100fad030886840284602101c1103d68304010478204000443fc21bac1be101f0c1bc00bc219e105d604f0e01e01ee1077080eb076b60dac06e10d7082b800b87c0b5839c20ce102700470803861f600f6103b0866b026b700d60f5686d841d580d5b05b001b086ab415583ac3c1ac00ac21961015604b0c02c0395a1e6107300330e1a600a610130832b071860c6004610430801807e87f07d003d0812b41158015a1ba182e807cb407421da00da1c0b40334209a1079600d0c0e58365a1ea107500350f0d50055082cb40540065a1d2d872803284094208a000a1c3e400e421b2105900190c3a401a42052106960490f8048078841c4206200a210110c0a58125a1c2106100096e04201e2d0716818b068b60a2c1bc1011682f000f07870b030b43b82042c0dc1820b00704005a0ec006c1c35803f9a0ac101600e60c1f98198207cd0de605e6fc079836820b410ee601a0875060d40054104a083730390702e60320867343480148304e601208073410800083c3f001f0207810dc005c080e061d800d8102c08660026070f66076681b343598159b00c00f4083a040d00059be1a800a81014087200320409030e660440802041998099b87c003c04119a1b000b0180c0074041a0205000901e00cc1f4d008083d301d361e000e01030086800280701000da682d3438001803020001a6820043a980003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b289d94c78cc2ca52b2986c98d0a472522c8905a187bdc5c5217129c94c222410ba22290ee88e0c418112e298bf58286c3f6616730f7985bcc585122299ae88a0c4585323d105044d0a611120bd110648b2245e9235c90fd987dcc2b9617eb058982af46ba20b3511e887d042c1135c986c987bcc2c36089b11e88a0c42c1226d104448364c10360c730665858c43f120a290b148319413a616530bd1878ca41930d9305a1896c25e93088906c98b224449229090fd987bcc47a20a43141885bac3dd616090639829cc10360acb0b1885c4c3f1216d305148319244932c4905214f1263f66161a9624c364c19d616eb0fd9831cc2c36081b0b2985e8c1625378984448364c3bfa17fd042b833dc11de0a43067585bac3f660c730f7985a2c19e60a6111e8828242c1216310fc4828a479130c29056c4b22662e20b170f5b8cbc47e1225b09844c29c42c621f889f84c270c13ba0bdd0bee85f0c14c231091e8448c263f6629089e84ca4243f661ef311e88dd441411290986758290a621328091a04898243f6615cb18684982611121ef311e887e2414520c651f188332a681315a90b188dd442c112809844487a9467e21749046485824198208f30439825ca67e33df10b068350a7be30ceb057585bac3f660873063985c2c15160b4b067982a64128a160906a087e6265e3088906c98297418d6166b0fd9831cc3ee608cb04f585fac2be6171311e882984141216090b1887e2414520c650b6985ae452e30b3104914c5c64c62383113384f9c6178a22709738c5b6410c609189338c2224596216e10f708f6c244e30ad90b4587a2c3f660873067585fac14d620d09038c5c4c13ba0a5c97d8c364c13ba09c313588594a57631711046d8574247630b110b244f6c679620a5d14d8896c6716217129cd8c7e8c3c6529b186c982774138626b10b298d2c42c3526b185e28290c15b20ceb0fd985a2a796334b106354b2c62c023f309a58c7ecc49630ceb10584e2c610360c730b75882c62c1a09429f98c8f4414c216091b1887ecc18d60a5d12988306c14e617cb1a18494c62e2609dd05ee8290c2dd63e31863982f2c61a136318ae58d0c24c631ef30af987ecc18e60ceb0bf5859ac41a134318fa08c34248631599064c4e0c645a2283186c987dcc19e616f30fd9831cc2ce6161b0b758286c6da123d18444856a413521f889ae8c364c3de61df30fd9859cc19d617eb058d8db46148626d1858985c4c2f4632d186698594a45a31f7313c885bcc6ea2167304ee8286c2e2530d18b0687cd241a31713052e8bd4613ba0a429ba8c33cc18e616eb05214ad461386165299a8c31cc2cd523518632833cc18e60cca9aa8c7ecc18e6161b0b758dd0262a31d9d049e8a1427ca330510f174b94615e60a730be5499462d5a1f350ae585f2c3f660a7306358306c14ba0bc30b894a146167a1fd29828c7df43d5d205185e2831927f231eed0b644be4618d60a5c9bc8c36343c992791852e87ecc18d52b9198b08206a67230c63052e48e462b8617129ec8c56d43ee92d918639833ca6b231fc30b9883132732331910ff54a6463f66164a98c8c21cc3e55219185c987e0c7b812e918b6d87e6c104e159c9d48c2004462238810ace82e6c2f8e08270ecd87f6c2b361f9b0b9d85b6c3b921f310420859842da2331184d085c22462308011dd0858e46222166106b08a4467dc208409888c32244822284104ce85c24178e08270f4d87e6c147616db0b2485ca42da124118400832245bc21649051d858ec3d36159b046d82f6c3eb616d10b84826842ca12de1864482aa4115216d10b8482b6c43c30b9b0fed4fb863b362ee185cd8e2026dc31d9d0ede856f411652ae1840082674178e08270f4d87e6c197616db0f548c386154209d09070c28ec7ec31e9b17b0c2f1c2b393761864485aa43dca2b6185838567418b60c269eb0c5ecc3d5d2d618b9a8d5862dd60c7305e54e58614ba160306a14c58618e616ea90b0c56d411e93e619340859225cc31dbf0b88859ba4cc309070f724e98619120b93046d85b6c3d361f9b051d8259c104e16490fa98347413393fa1864c82b625f431e250fa94de862b3a2c210fba4ee864742159c95d0c7ccc3ea533a18f4d8581a474335a106444f68617361fc696d0c34743ea535a185e38209c184e1e9b0fcd8316c147616db0583859243da20ca90f724ca865002159c9150c76743c4e16671a50c3374494316930ede8264a514317b30400876742b3a0bc70be387f1c3d36159b05cd8289c118e166704c985a4c3b7a0cdd0bf2830543c993e218446856725c430b55048c823624c431ec50b0282be254431e15053a4c8861b26358112a08350a58432b4106234d08610e61e8b046c4e0862cd60c73048d4c0863e8a0cb10ee485a745682173a93e0c5b9450020a9d19e0c259c47831e9b05e34f7063ba61e8296e0c364c3de639410fd9877f4560131c18ece820f43c7a09929760c2f1411b136c19ac08250c46820ca50f0d8346c10e60a730f458222c6d0138c18f658272c3f66087306758786c6e83358111a049d063ee23b41849287aa25683159b0be34cd062b361efa91a0c364c2c8609430efe895062d6616529ca0c364c3de61df30fd9859cc19d60b1b1ac08594c2d6609429920c7a6416b122418444820bc3f112c41864485ea410d216489c20c28ec2c91284185ed87f6c3d360b9b04b387f1c5002099c9dc0c7c8c19b92b8184448364c171216529ec0c5acc14060d429ac0c2acc128525818b8487c2419e231818b588210243030ceb0fd9832aa5d03087305754da06193208d89340c7a6c14753a818fd985fac162532818f4d82e6c2d361fdb1a40c210419e217089c40c2d9c500227009840c20043b361fdb0420823c42e1127018fe38567276031e9b0b4d4ac0619d616429980c3114140a0c649e80c20043b361fdb0b8487c2411e2310185588210242030bc50b6c4f8062c920b9104204d80619121e3b0f9d8241c16ce28010f72858942c920d1104588772250030b930ad982ecc3ea5) (ReplayFast.packedGroup 6 0x1eb306324ea5612e2166305048821416253c958b398286a592b0b2d05974d2562b8a1652924ac261c17361fc71b724c25618e209c5047c4fc5612362024978ac32f43c31371584398342a4e2b1fb30639833ac1236231590128250a7a2b36a90bf84b45610020c890ece82e4c2ed20ce905fb85db4424a1649051d858ec1a761e9b0acd8316c17b616fb05e38576c3ece1709043c826743de217231ca249f9618ca0a450fc44af963de61f8899f2c5db42fed23e58b1c878e4135d2de597b28235a6bcb34e50ad48e79618d634e50fd9824c44e093ee5865687ab4177d36e586b6856724dcb0cfd057e8337255cb08a3066e4cb962eda0ab10f844f3962c1a1e2e9672c2cc42c1134e58444831ac2cd61fb3063987dcc2be63a6497b2c58e4179d376586c9831ac2cd61fb30639833ac123635811e3c8c8824acb0d930efe8790a52cb1ee50b038341c3d361f9b13c285b6c2ba13a658fc488f4414e20a089132c2c543e693c658bbe835f414b934658444831ac2cd61fb3063987dcc2be61f8911e88298414e21ff095d2c7fcc165133a58ada82bd2474b20251e248572a5b4b2d910bf84d69619ba25a59b7087a4a734b23e90f794a6963b9216111f92486963b3a0b93067185b8c4d4b1f53066e82d9c17361e269152c7c742d393ca585c985a6c3b361e9b05cd8239c16ce2a589052c263418593f258fc1877241122088c9392c831471013b25850685f5a564b0b9b05b34cc96172638810ace82e6c178e22a10f4d85c8c12ce1f529092c2fdc11621f0912128cd042fb53a258bb6835b42c1d32258b458586c420216529612c2e6c16ce1f529212c20043b3a1769067487ee2404b0d930559895025f8b1fb3044d4df163c1a0b030b0a8ffa2578b24f90fa94cf16191216490b1d8566c3eb6165092e2c7cd45ca2160894e2c2e0c3bb131c58b2487e4413a13ec59d8285b6a5d8b08890b0d82c6c3f66167305f9877cc3f1223d1049885b22498b1f1d0f4e4e31616221f749462ce204196a20c585cd8261a7e8b0d070f724bd1617260a3b069d87a6c18b6160705e387d9c3dca099d0ba28e5163c3a1f5294a2c32242eda20e11bc287c242e1208b11f424e916588a1ee5137c857e42e4616929622c2e4c2e8a17b90fa98a11619c616929822c34cc3ea5204586398fe1610360b1297c2c7c246f0b21e11c4049e1610020c890b4d828ec470b08410b08859225b0b080104cd87bec10821dc10ae087ee2430b0bc3052e4fa162ee216489742c31cc17961e349342c8fa41a853a858fb0878ba550b0b6d04b6858fa450b0bdb0f4d857ea590b2c69056c4d2161b261dfd05214e216101a0a0d04da4c21644d216089042c286c2ce616f29782c7ecc2b95370596b08350a4e0b1f730b044ec163f3608269582c200412ce0b670f4d82e6c11b61d9b0ae88a416122208409882c22245ef208a51c7c8e014190216e10f708215c440b33e90fd985fac77d134058ace8cf043ea5380591e887bcc2be61df30fd9831cc2ce60ceb0bf5859ac16360b130b898bd441b260a430efe8334c2ca617a31f7cc28bc14b92ef984ce824742c9126f9864482e4c184a0a250b2487d4c1a760c5b0fb3493e63d3609669c7cc25a41ad20c1711e88d08413e52f798f008dde61b260901173c8280474f217fd0521833ac2dd61fb30639833cc141216090b188f7625cf30d930efe8785c74f338310504858242c622c789e3cc340c2ca52c79931c89ae477720d410ba088c242e160c9917dcc3164148627b9974082a2a77730889059289ea4435222490fc489e6418520c71053887d0467323eb9852e8290c47d20c6a935cc364c703220b904e9856644862170b0fd98352c2fd609450b5c85c4a4173088906c98c96444721fb30f7985c2c2d160c6b044d87e2419320a5d0ee2830a42c520d030b6c8594c2d7a1e32931cc8f645072325919ec888e61b2608cb0bf5831942e260bc519684a0e61b2609d31eec87ecc13d617eb0b8985ae413ba297099ecc7ecc7bb123d991848f76611121ef30b4587e243b8a3c8894ecc364c16021701146c877f418a60a43067585bac3f660c730ef5833cc10360a09133482c4a51b30a5d1c18831ac14d60a090fd9821cc2e421e710b38834842fd61e8b05f58840474d1395986c985c4c2fd61feb0fd9821cc2c361f1b0ae98594a54b31fd30fa94c9661112161b058d87ecc2ce608cb0ef98a1663f121dc5063248166192a28989fccc2d7c2e1a15d69bccc2ce42ff127998680821c460312b999e248594a6733229904e18bc6416263e990521833ac3f66090b0b458b9c27d330d930b2985d8c3c36087305f54aa66168e0cc71bc848a662e263b19050d85d042ce637e89c4cc3634129928998ba6885a43e8e268116204bc6610360c730b758bd42763317130fee87fac10e6096a9e8cc7674192a27c1064e82f1c3f8e1e9b05cd82b1c144e09870496833743b7a08b4990cc22241b260d890ee2826445ce216529c0cc27743c0633a8980cc22244c621f889ff4c7cd45fd3356106a14dfa62de6160893f4c21cc14553be99154889c257d338210b294cfa62d160ad891f4c7ecc19d53de98bf58286c3f6616730f7985bcc7dd131e99ae88a0c47dd323d10b044bba617ba15dd1374c5c4c75d32b9106a14aba6179632e9863985bac12853ce98589826f42fd61fb305b54e3a61002388105cd8766c108209110ae88236c2db61e9b0fcd8259c104e32a096b4c266c2b3615da92b4c7a6c2b360b8706238f64242d338810ba682e6c198d36698ecd821024cd3167115344e9a62ec60b129534c79c42ec532698fd987dca44d30b3106988248a58d30b21046c4d1a6178a0a43067587bac3f660a730f7982b2c47a20c6493d4c364c2da6164519d4c5c4c193217eb0fd985c2a6b5316490f728ce84147529a98ee18594a635315b50bba486a646121ef29f54c290c572217129b54c31c43f1126a985cd8766a75531e011bc48785c4e5122a986c982c4c2e2616bd0bd1833642d161e8b0fd9821cc52121e1b196849ca614c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb70f0b8e40a7607161b048d87ecc18e617eb0b3585c4c589a0b129c81c22bc637a247d05178364c600623d10f79857cc3be6202d0fd9831cc2ce62db50bf5859ac163636fc9801ceff42e2617eb0fd98262c1a722d4c9dfec364c3b8617c3137e834e45bfb098b06c582e2c3f660c73053985fac12361e6b1b7ecd5342ca526fd84448364c46fa0b130bf58286c3f6616730f798586c113616f30b298bd34164a08450b5c878cc3f121629040448df64afa17a3052e8c5f418d5257d86c98594c2c36317d8fd985e2c3ed60ceb04f5889a43d7216a5148487e1412862c7d850685c0a68fb23c1051d491f61b26167905178e0745b6a314d1cba8594c2c360b1b0fd9859cc2fd61df30b8982c4c47a21ec305318a372637b231d160e828bc4c7a17130bf587fac10360a1b0fd9821cc18e616730f79831ac2c363b8d0bf985bac2de623d1199e82c943c8a3b74999ec364c727a0a630431829745c9a16529c9ec364c7b2a1f250ae28594c439a1ed30521498f61b261ec311ee82c4c7b2a17eb0ff58286c164a08a50ae287ecc10e616730b0d8ee342fe616f30b298cf7615a621cc91eec22241b26166305318218c599a23d1146e8594c2da60ad304e18297418d60a6b0fd9821cc3ee60bf30f258c25471bb21cd0fc44a3761112161b0f0d8246c1a361fb30439831cc14e61f730465833ac3d161e4b0b358222c612a0a5d0fc4827741786369d1dce830e414720bcf0ee782cbc2c5e168f06978235c2f5a16310b048318414c21e2f0b868db32773b0d43063282cbc1a5e0c0d0f6285de42f5a3f090404878bc141a0a31102c824ba6d3b08890b5282c942e920a4506a18582419320b2f0ee7858bc2d1e0c0d063082984745a2e91046c8235c539a0bce998ec334c1485231d86c9824e413160d8b05c587ecc18e60a730bf58246c3cd617130589888742ca60863160e488761386241d160ec7f3c2e0a17ce920ec298c7df1381d8444880b447a229ed065c822e4108a17130fc485fac14361fb30b398262c2de60d3906388202253db088906c9882b41066179311568218c585a15c5058987ecc3fd6081b0b25831ac11360873063987be42fe61f8b051582eac19961fb10638825c418ca1f891706830e414721e31063082ee43d861fc30be1824043ffe0a61052e8250414821f3d0b64878cc79d215ed0bf6879543dea15f5053a8300c794a3ead0f1f820dc2ede0bbf0fd787b7c3e9e170d0b36886b65d22200c9f56ce8b42d3a0bc70f4d82b1c2f4e1de3049648ab6143e0d3904c582e2c3f660a730bf5879ac6a9920ad86c98b4b41a72098b06c587ecc18e617eb048d8a6a42e252d2d86c98b0b43f66161b0b298770c2e261feb043987e2c1a620bb89d16c5eb43f5a163e9916c2e4c12ce1ee7177a4b0b63ee617eb0b8982c4c15720d790404480b61b261ef30af9877cc3f660c730b3985fac1b160b1b0b8982c4c1a721dc31eba4a7364e0226a91006487362c6216c90520858226d9b27010ace82e6c104e1d9b0fcd85b6c40192ccd86c9857cc3be60c730b39859ac16363f4d95a8829725e9b0b130ff5821cc3f162b4d869887ae2669b17a3052e85f0c5a9b0d3114da4d5362e260b130be185e8c14b9314d8ae28218c75023b749726c222413860a030b898ec6472b21f4904a08f7a2589b17c3053182972489b1dc90568826c46fe9304d867585fac2e261ec30fe98300c14853b8d844487bcc2c9630950fc44f6361726090705b38c3d43dc9398d867d82fec16720bf890c6c7d4c124a1ee49746cf9842c0d368d948687bca4d1b20f506c94ea361b2609d30b6989ba2451b0d9305198b2361626348d95c88250a491b17d90aec821f41705308d856583192411b0c891070859242c4a3761136a4ec365a1a08009586c364c2d16161b1b9a4f4361606210c9686c27442ba2179114824e4362c36290d91f48250a621b1dbd066e484361a8627b90bcc4b836111217eb1ef487ecc3c622be49906c364c2ca6161b0f0d87ecc10e608cb0fa587f1418c9200d8400827444caa37f58bc8821024feb16250fc887b9445aa09d091fac364c3de61df30fd9859cc2fd60b1b0b8982c4c2b8636f4977ac22cc3ea536f58fd18594a4deb0b9305ed87f6c3d360b9b065d8259c120e1ea90f728347461eb08c50fa9483d619d617eb06a18334c2e2527758b9d8772276eb0d930b258586c19f23d7584318594a5aeb0b930662895d6728a169c9cbac364c2cc63bd50bf587ecc2c96161b1a4a833e274eb0a31045882e3c1a0a39b49e3ac78943dc92c758400831b47dc20841143ac7cc45f0930758f4e8567418da1f1c97dac322415b61e3b18e24eed610021d9b0fed821041562090896dac770c416a21b50b894e6d63f8629b58b89876e4436b1feb043987e2a5d6b080105d0826843fb13ab584008322413a215d10bc887e44470934b58400827442ba209a10ae082102416b0d050ee1831141371373597608594a4e6b17110ae84ecd6100217090f8482dc462013d358b54832243e5217091c9ac7f6c526b0b9b189ac7f1c2d39213584a185bac546a0c730fd18fe12746b163d066e4a8d61b260ceb0b7587ecc18e6161b040d88e442ca528358fcd87dea606b095519ea882c27fab0b71042887aa26fab17eb1aa88206a77ab1e050b3182c4a67ab2e850b7548f562b6a0cf49eeacc7045bab1da311504d75617ae08ad041b4e7561912388105cd87f6c2e1208a90f9489b56133a1ee506138316c160d22d5868387e6c2db52cd58f57834142f9d24d58ece87ad47eaa083d066e483561152099c9faac7674196a0bbd0f5a49d5670aa08009daac58fc2e5a1e3e99aac322412ce1f670f4d8316c16760d3b0b2487c443e621dc89f2acfd842d352e5585c987ccc3d3926558f088574274ab080105b687c242e12099d0fe087bc43f9a0cb49c2ac57042f820958982ac78e43b9d2055864485a6c3b361e9b05cd8236c3c7615d10688859227b2b0b130bf587ecc1316164b14cac24e419f131958f1c8235a432b088906c987a1412be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f850f4d835bc56b72bb104d74cd6e1b263b1b05e385f1c104e1e9b0acd87e6c170e0c47067385b6c2b6a15d111cd85c4c2fd6081b0fd9831cc3de6161b066585bac47a2165311f58250c18ca0a0d0fc2835bc2e2209ae91cdc364c3f8617c305b78926c14ba0c6b0b3587ecc18e608cb0bf5857cc12360b1311e88594c1466304d0bc28319249372c4911248a26e12860c030b068283412de0d6f138dc32542ee93b1b948d87f0c2f860b6f0ace859b44d56096e928dc33ac58922790948dc22241b2617130bf58206c3f660c730f798586c11360ccb0b7588f442ca623eb04a1831942c1a084504b787e24143a159d0f1987eb43f46176e91f5c2224164a15c50be28cf2a4bd70cc50fe94e7ae141e0bf704078daac2c1e336b0fd98ba2c78d6081b063985bac14860c030f018580c3fee1e0f0b88883ae2ba208db066d87a6c2b360b87062388f5266d70ceb0bf58250c2e261ec30fe18243c2cda0a0d1c408783c17360c951c7482d1c198e1e4d14558a31278d71d9d0635829743e7a2c4911248250c18060a0d0f07886ac17361d9b0f138ec3419ba08db066d82a544b571e9b0acd82e1c188e31a890d5c2b6c5f6a2eab8588857426d573cab1355c92c43f660c6b052e8b12441613cab8be1896c2595738311295882ac615617f69455c23541b1930ab865b8b72a4157088906c985b843dc2382b0fd985fac2e2617c31154829747ce22be89295c31143b8617130bf587fac10361fb30439831cc3de6098b0fc58332c75161e1717e585fda48570aed0ae94e0ae1b26168b0b0d8594c178a0ad897e5c222447a20c650f628771467970d390fc4878c42b712dcb86c98832c173a17c3131885c4c47a217eb040d87ecc18e6161b066585bac2ca60a4305e28e06418ca2271042282644603120cb942585c4c16262e8b0fe187ecc17e608cb0ed587dac19d6094305218364c3ffe0a0d0b81857b43f0a2c4b0b2982c6c2ce61df311e88873464b12c4b85e285e8c18ca263111e84a12e1b2617eb0ff58206c3f660873063987bcc2c3608eb066585bac47a2165304a18290c178a0a0d063287e142e052e8b86c9831ac2c3636fc9d45c22243ba217d10adc48a2e2e2621b50adc4b22e2db609d09a45cba442ba1248b8aff834145a15288b840d831cc14160ccb13054bc2e3c061603173049c2e3d360bc70f4e4ac2e144e1e9b0b9348c2e1a0a0b129e85cc8941b252d0b86c9877f42bfe087f059f87acc3efa1fc31f544b82e18d6360b8af4829724c17088906c987ffc130a1e8906c4876a44329340b8ee182ee24817168d0f664e02e3ffe087505f64c02e1aca370305178dfca5fe72e911d864dfce63a617130bf587fac10360a1b0fd9821cc18e6167306b987bcc2e16098b0fe5858ac12561fab06358586c113617f30fc587cac1756096b04758332c2dd616f311b98215c19ee1f9d1a4288f44187227a291b9c89cc42e63973069c8b5345839397384448774417a2080890b9c7a9474e634e30edb85c14136d3a73869c88f44137221d29139c32dc44660b9d0f5e82064183231b305218250c6f661e1711e84dece11120d930f0b89ccc2c82080905bc831c418ca1f8904e98291458f931b38bd285a943c2e088906c987ffc4e6616410404831c412e21f8906c8887345e6616530b0e87b4c710a0c429799c364c2f2623329399c22247bd22b338504858c46d512333844487ffc2c8209410404831c412e21f8906c887a34439a084d0af682834188617b505fa488ce14ba2433061c85e944f45243386c98785c47a227a30f628e9e412820c650b2087f7410120a03121887de42ca63e711ac0827d43c6529d38f0187e6263a7386315694874e3e2e17050b8b4bb4e5bfa0d929b69c364c18d6161b1fa64ab4e49261e17160e832dc115e375311e887bcc3f6617eb058985af410c62ccc9ba9ce94c2d7a1f7904318d54c7062377916a9c59041011355386c98dc8c138609dd0b298f4243c361e2104398342c3c313a5386c982c4c2fd61feb040d8286c3f6608730639859cc3de6098b0b25824ac2c361f2b0af58332c2dd616f3049c8e64c2b8a331d0b294e64e11120d93063282be42da60c7104b887e243d1a17490564858241282178d17a88248a4927088906c98770c2f8608af1a418938c5fc634130b5e8d74450620b130bf58206c5d061fb306398586c11360ccb0b2982f1418ca1e33042285ae410120bd10b14828043f113413852e829ac10e60d0b0b0c824643c4229d897f1c22943d4a34e31b7187ecc2fd60b130b5e8297414d6166b0439831cc1a1615f3048c8340447a136e3844487bcc121623d10b7087b841a0233e9050c4d38e74c608889271c22241b263b030b298571410c60b130bf587fac10361fb30439831cc3de60c6b0545823ac199616eb052e889241286246306328c98c74c71dd10be887ae264c7088911e882b843dc20b99163e4918e3f0a2c7c9c31c30e4147217a50f9285a94196e08af1ad149e8e2fd60a1b0fd9859cc121616f31e41878626b47088906c98948c3b8609c305698785c583a3723058985fac3fd60a1b0fd9821cc2ce61ef304c58592c2fe616f3049c82be418e238dc9b91c5af43ef20a5d0635829ac3f6608730fb98342c4845252391218785c583a0d9314118594c2c361e1b0fd9821cc3ee617eb068582c4c2d7a1f791211c78643c420a089411c222410c60b130bf587fac10360a1b0fd9821cc18e616730f798242c1316164b04958226c3e5608eb0af585bac2de60939057c831c42ce209710fc4878643d1a163105ce8248c3c6617ed04448582418c20a0104a087e242f1a16ed0b818310c181a1e9d05e38209c3d361f9b0b4d828ec2db608d705e7858bc2d1e3ab49121c364c69063b830b298960c10c60b13050d859cc2de62b4d04bc82ae410113b838f0d8ec0c10e62e83068582c4c2d7a161892c1cba0c1626354d0b5e829ac6e2a16189741c5fac14361fb30b398242c2de60a191e41c78842e420a089a41c364c2f161f8b0fd9821cc18d6161b0ff58dbf26e07) (ReplayFast.packedGroup 6 0x17f69997c566c4ee9232f8f3685db4121d2d2f86448573c169e0bf70bd9825b4425f388117c282e6c19621fdb1748883842e1209d11e17c5ca42c912c2f840082e3449ee25cf04c082e042b9e0bf70bd985db471022f8505cd8933c13b617b11cea8a5145a2925cf94e785fda739f09551dfb4a73e191228cf061f85ecc2eda388115b08be1417361ee50fed85c243e522b971267c32243d92348a9467ccd3c2cde17b30bb68bd3e71022f8505cd8766c3fb62db699a7c20041912224f14008259c16ce1f670f4d82e6c18b608db0ecd834ec13a215d1132a834447c01224f864482e4c6b1e084906888574411b616db0f4d87e6c138e096706838209c3dca3d8f0f298c1d27b1f0b93172a87d4a6b1f0801064482e4c43ee176d06368257c17fe15ff0bbf85834681e3e0f04e889954761e1f53184787b94766e16069847c322417260ca90f99859244e160a3a9d87c322412ce1f670f4d8316c2c0e0d3b0f72832a42c91290f85c98bf9c5f423e569f07c3224172608db0b6d87a6c3f360a3b04b38341c431a16489a07c2e4c3ca62bf70edf8585412aa2c570677830e47ca23bf7939b8c0d257ef171105418574411b60cdb162b87a6c2b361fbb0b3d8c90243ef0c891c408be1473aa0b9b0b24881543fb60a3b0b848b3de3d3608db1a5a493de2eca1eaf12db821b471022f171f7082e6c13b61fdb05a387b1c4cee257705078263468ed25778400832245f0a3db704e483604175e0d450bd8499de1002098104c782fdc3e8a0d450bd88be1268ef080105c98f6dc3fee08c50fa287d4c74c208e30f0e827444caa162d04d0821027b6f2f8516dbc5c245d2234b492dbc2004191217f70bb68e20456c22f1717c282e6c139209db0eed87f6c2cce17091748827442ba2172904d0857043de23a450bd84dcde162a3034939bc8e943c693b378f4d8acde2d360a3b1f0048cde14c20915049a4b4de160637c506a1833ac15d61fb3043985c2c15161e4112ab498de721a16529d1bc364c19d616eb0fd9831cc2c36081b0b2985c4c16261dc313eb835143b5e2bd70fd749f5e3dde0bef15ebc318c6da533d79aeb856fc137e2a3504a14d75e2c2a0b03126b8bd5c1a860d7f0b75825545d0936d784af8767c3d3e1eb30b06825542c2a0b0317f4878d249af0d9305a185d0c17fe0d130f598eba25eaf1eb3151a8350a4eaf1e6906b48273c3c9e1e8f0b0687acc3efa3d0c92abc222418b21799057082a6242af348d0b894f95e4fea1ee514b28341c2f221f9b16454c95e178e3b011a3d4f15e2b36099a962bc23144fea20551a3d8803411b61e9b04e3893125f2f388105cd8766c672d3b978b1e821e2572f20e10b244ce5e2d1e3a1691cbc32242b3a0bc7041387a6c3f360a3b0b6d827442ba21f9111d84da5e10021d9d0fc1825942b66280106b38bf9c2b361f69047485d7416f61ea714e24fc5e56820ce6978bcfd8412cd37178b07859b4121d3b1784b887be2562f0c450ee18244c2cc60d39105a8945e2e8215b89c8bc905c2e260b130be18ce427c2f20170f1f4b85e71020b9b0ecd8e85e68f6159c950bc218c18e20913040482ae415f134179aa68905e16fa097d052e4a05e500236cc980bce5cc2e6d20179d16859b4177d2fe784b382d9c3ece1e9b05cd8316c11b61d9b069d8ead26bcf0d9316558e91c2f2608d306228770c2e2617eb0ff58206c14361fb30439831cc2ce61ef30b8585d2c18d60a8b0fc58332c2dd616f31d4588d9c12060a0d06a148d9e11120c8914d38203c162e0d6f054c88f4478f60c65053085b1412de25a704d785c442ba208db0b6d87a6c3f360a3b04b38341c50021ee50fa28592474c20bc90fd687e243f8a176f0f188d69e12e2080892d3c340c2dd2179894d3c767412860a430b068300c1a060a03052e87cf45e8e28a7050782fdc2c1e1ff711a38783a514f23d11e3d831942d8a39c71b138b09c5002096705b387d9c3d360b9b062d8236c3b360d3b0ae889aec756a171104c74d89e10021d9d0bf287f942ebe0adf0b368a312584f1d9d0fc188f1c435631c705cd825742c9e0b4f04c387c9c2dfa0c950b3687ad2478f094f051f85ebc157e166d1b664e71e2e6229c78f2082ee2638f21ab05cd8766c761a08db066d85b6c3d36159b0fcd82e1c3ff60c470683856d43dca0cf50b8882c4415892f478ece8285c152e1e970acb8345c468f21ab0b8882e6c2ba21e27046d8336c19ba1e9b0acd82a54170e0c4710b04e91e5da63483155d8feec5002088906c98baec141a160d12fd87ecc3de60c6b0b0d8226c5d1616530ff58206c10e60c730bf987cac175608eb066585bac14860c030b008c41c142e0a970b4487f9c3d2e15971c05886ac17361d9b1d868236c19b616db0f4d8566c3f360b8706238209c2b6a159d0bba859b4142a35910ecb4c41e111239eb11e88a01c2e0617c30eee88fac18ca08450fc4828743c66334d0431834e2500f08890fff87e1418ca15c511f585f141a721fc30fc4857b43c6216c90ecc87ae24bf708cb0fb5833ac2fd60a430b8982c4c2f8617030fc28785c2c02088906c98e7ac5cf616530f0d8246c1a360b1b1d81821cc18e60a730b39878ac2cd6082b0ef982974136a23d1055e83194641a0d290f14820325cf70d931aa6828cc2cd60c650639857cc47a13c7b86988f7a258f7159b06734d1ee178e08270f4d87e6c147616db1d5a4feee1912096705b387d9c3d360b9b062d8236c3b360d3b04e8857443f221649058889aec141a2ebb94868d2345d1526bb84a78237c75692abb840782c5c3d6e1e6f06c78d4ec1766280118ed8259c2ece1fc30be187a6c3f360b6f042387e1c2b6a251b144d8290a6a77335b18ed87b0c3f8617c305b7880ec3f660ceb04a185834141a096f06b7859b4192a38811c748a314173608d5154c480ee1b260b9306358586c14ba16531624820cc12861f530b068259c12de1e9b0b368bd8263b70d9305c985c4c2fd6081b0fd9831cc3de6161b066585bac47a21653041988fac3ea6094306328259c141a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb30635914828dc30d932230857f43bfa0bfd0bfe87b3c13fe179d0fce8214c18a615ff0b2187acc19d60aeb0b7587ecc10e60c730ef582a2c145615eb05e58206ce2c20d0512459b5843e6a173504aa858dc1afe09150bd6826fc161a2f4f170b8eaa42e1d6d6185309f1042e1e16370eea825b45e9e0a410586829d4137d71618ff7999843e6a173504aa82c54124616130b89878142ec56661853085c3c2c6e7c410eea825541afe0a410f20831b43f320a750637826fc1a8a171105868ea4288c364a10f5787acc83424da12030941861aaa5c213e2050186b8420943067582bac2dd61fb30439831cc12560c6b0f958206c14ba15dd04ee878d42c265ca10b20821341a5d4da1a8909d686c3423fbf06c99708412861735057585bac157a4a20a8d0d70842e6961a1ae108899283430d43067582bac2dd61fb30439831cc18d6096b05e590c841a5e4aa1a95082c543c6952a18eea879048e420bc30fee57286199a1e8cb650c7ecc18e60ceb1f8a8350ac9430b8d22109e484f6427f2110128350c6e0a0ceb06aa89e42fe43161b048d87ecc18e615cb0b3585cd48e430d55052e5ec86c64220250b0d87ecc2b9653218b8a87cd2c64317151ff450c863d660d431b828ffa419d61fb30635835548a431715052e5e48618065a21209087acc7f7e51218aee970843e6941218eff82cdcac420a5d063589c542cd556218b018bc2c3b7e0b0d107556886b8420d550b9a5288610e60c730af58206c2c26230b10df570862b960bcb0fd9831cc2c3616eb118a51086e60246410ae7877fc2ffe0b3721e0880942c36091b0fd9831cc2b960ceb0b3582984191e096d17a782c343b7e63c1272082972c78316030b2150f0611120d930fff91d04a1820d43067582bac2dd61eeb0fd9821cc18e60a7304c5831ac2c361f8b051582eac12d615eb05e582b2c14c216530647825b45e9e0b0d0edf9390414ba1e150520859043c8216750fee877b495021e2306a487ae418ca15c5069c5430682825f410edf8580c7f7d5f4185868a43418d60a61052e8780c49dd4741a0a09ad0414c27640b5a0c364c1a860ceb057587ecc10e60c6b0515825ac14c20a5d0647825b45e9e0b0d0edf8785414821e410b3a82b4c3fb9414184a185bac18e60bcb2720c3554f881764186818240c5bbe24eea320c7accb88209430b75831cc1796081b058982af4f88309410f1a571061b267701244085e4c451a3fbf17749a10413ba2156b420c364c1a860ceb057585bac3dd61fb30439831cc14e60d73048585c2c2d161fcb0b15831ac15160b4b051582eac1796081b05658d05c3c6a0b130b8982484186608630bee82464148262812540859d4136a17f533408ac3464323019052283262cd030889054c8364453a60a8904a252a0611121fff0564877b2c50308890fff831945f720c991710962042fea09b50b3a835243bd95881844487f241b21488186c98594c4d1a1fb306358db4c14ba171315c88f602ee03161b048d87ecc18e60ceb0bf5859ac40e20d42b980c322417261da505d285c94154a0a611f9f834143c0a3dff0fab85d5c1a6e1e37056b85b5c12da1eb11e8087c2417360bdb0bed820ec3c761f3b05038241c3c8e1fc705b387a6c2b361f9b0b4d8596c11f615fb06a38289c164e1f0704638769c114e2fff0fa9828943dca0b450b24834742d392fff864485d142d3a2f850f728309476be16489effca5fc1a860ceb057585bac3f660873063987bcc18d6089b0bf9828ac1756096b05e582904128216410f20878d41aaa0a5d0fee8270c102636d313bfccdfc3c653b7f9380887842e11337f844487ffc143a1f890b64857b42bea0a7494bfc25041b2637bf0b018240c7f7e0943067582bac2dd61fb30439831cc2c3615eb040d8594c124617a30b094fefe14ba290d06354defe12860ceb0b7587ecc18e61fcb0b15831ac2c360bcb040d826d47d7e1e3490dfc334c12453ebf86c98355414ba0a0304ee8594c2c260c330bfa85fdc2d22096d049782c342b3a3ec504e84fcfe166e0a4104a08790412860ceb057585bac3f6608730639831ac3bd6161b044d828ac12d615eb05e5878d41aaa0955052e8cf7c1b262fb90fee883bc161a1dbf1510859d42bea0ad30f118594c140a0b630f194cf7e3c06160310778b77e161a1dbe9aefc2ca43f1125df8bfb82c143d5d29df96248250a63bf0841067888a927dbf1e190f7c4bb7e2c36091b0fd9831cc19d6166b1cb048b7e2d3a3cdf8644876743f060d1d05548f6342d32248c906fcf4d419113f5f8f0282c4a5ebf17d90eec8568418a13b5f85c987e0c773e0d8d0ee6878742b9a0bcd16ba8fc943ea61dc90f728223412ea174d055187a8c2d1e225f8400876743f060841066e82ce413fa2f9f069285c643ff12f9f858c8218413b2167c9dcfc20043b3a0d4d04a682cf4533e1dc905e0825d418a9299f85c982f4c168a09a29f4fc3224613e2b969b4fc24ac1956240a9d4fc322418ce3b1f1f3048a7e3b3a0b9304c985a4c3b7a0ac3069982f8a613f08010ecd87f6c2e121f0905b88c602763f0c890b338799c17360c5b0fe3830ec133a08a90b844a47e10020c890ece82e4c71020b9b04ed87f6c2f760ba70b338f7542e121f0905b8822a42ee217290bd8826742f820bc70be387a6c2b361fbb06bd8259c2cf61f5306ac87a645dde31ef8b4987a4c187a1da29777c2e4c3ec60933044c87f6255df0be30b494cbbe19121ec90f848567469df3da10fed493be41de38ef8f5785a142fed30ef8b0a8e73a41df1d9d05c98e5bc4f5e0cc305618223c2ffe17b30bb689c042d26256f85cd8599a72df0c890ece87d7411ba1dff0f8785ecc2eda270105cd8766c3fb617090f848d2d4499e08db0b6d87a6c3f360a3b0413883542c9127af86448b0bc5a5e39af0507830fc15be17b31197884ba735f24af0bd98a004191e167f04b382d9c12da1e9b05cd8be1411b60bdb0ecd8d2d42e1124af9f978323c2cfe096d17a7482be3fb63db69f97c8cbc71020b9b0ecd87f6c7b6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2156be64c22241b261e8506c28567c2dde1fc311455132610020c0d1f2a85674710224cf042082f1c2f8e0b9b1bc287a6c2b36088704c38789c2e120b87062385e84e2921d9d1d92856d4b4920ad7067a83414127a0cdd0f9e8297418d61fb30bf585c4c3f861fd6b8a4c2b74f4920cb5050a859542b6a2cd5067a8300c15ae17c30af48ec62f4930a552d24cf64476496a49926782cda94930adb0f3d8241c15a209590f6c87b92b8931fdd05dc835ac14e60c4aaa24c22241b260943067587ecc3de6161b044d87e2494121652a024c250cafe22b9906755be26191209c90fa287c242d320bdb0f4d87eeab7131e050682958c47a0209eea9c4c2e4c3f8e0b6716d085a72bb1329df1fdf5b626178e169ca6c4c200411e20ba105ec834928b1308010ece82e4c3e1217090f98822c4196208410ace8e20411e20bc705cd87a6c3bb60ba70b339304414760d7b040387a4cec1215bd38048794c1a496c8984009422471020b9b04ed87f6cae121f092df887a047d3e17b0a844c322413922f84a044da8243fb60ba70b3387c24aee21692ab84c20043b3a0b930ecd87f6c174e16672608821043e1216930b2e82f4caea16d09bb1885c34166d750986449242417361fdb0b8487ca411527e08a484c3224120e1fc70f7285aa42d397e098f7282c1c18b60c270b4e5d8263b3a5a090b49859743b457a099c9a87c22b4134c113504c2e6cd9a14a098be29a022e4130c670b338799c3d360b9b062d85a6c147609c70fe3830ec88131f090b8493e4445496809850e878ca90130c2312155c02610021f090b8493e448ea24ff104d082f629fe3080105d087bc2afe309430f198bf1419d57bf18f768574ab7e30c890f8485ee42d260c670f4d90fc62d360a3b1d9a85922dbe308013cf883222ebe30ba32e888e434195e7d70bcf8c7dc419e21649051d878ec3d360b9b05ed8766c65ca0840b778c32242e120bdb0f4d828ec1a8e0ac70b2482634123a162cb978c7a6c2b3662f185e38571c45497cf18400832242c0e1e07048387a6c2b360b9b0b4d828ec3b4e1fdb0b3387c242e1216932ba88210416e21649045895dc619621da2b3b8c7f6c174e166718409dd443e114b718b8482f6c3d3608fb0afd8de62fae36d3104b285d942d5e6570bab8c7c24d3621708b2b8c5cbc10021d9d0fff999c43ed20ce90b6785ecc500215cf06b395c442b36178f0efd82fe2cce30c8906c99c6c4e1a217b314008259c16ce1f670f4d82e6c18b60bdb053d8766c1a761f090b84828c49f2269b122d885dfc2e3e429138288358c2ca61dbf052e831ac3f66178b06758350c18060cd304e98340c2cde6db1060f9f6c6766a08b10b245b6c6140a0bb9057485d642e220b36a2d8d5c447f7e0c63048f5a6c61912485118405c6c63ffe4eb10f9785ecc16da0cbf3c688fefa9d630d930bf195c447f7e0abd063185e8c12865c210b299bcc450020b6d0636825b4113a096706b382d9c3c7e091f05df87a6c2b360b9b20d08a8d411b61dfb0ecd8340cce616f318fff825fc14da4531069f59cc659aa53310400823c42ee2084119aa8773aa663080104028eed42b4209d1046b5b4c62d5e49310b9787ffcf2621f2ea298d41842e69793185b685db48da21e2ea498c5cbc2d1e5e30a898c7e24138a3300a098c5c24450a1ff8af18deb44e1a25a311fdf5d8c68da20cbeab18d6f842c3d663185c9918c63ca622a4bd18c8f0413395a318f9e9c8c414c61eaeb918d1b443d5e080106c982e4c18c617a30b298234caba27bd133e885c2417b61e9b0b4d8351c158e09670fa982cbc9ba21e1d0420858b42d62098cb3e8c2cbc15e21fcebde8c2e4c3e120bdb0fed87a6c173609670fe387d4c165e1e1d0b4e537463c3a08d504965574610020b930b0f878fc15e2170905ed87a6c2bf60c8705638259c3ea61e1d0512824b4100a1fa10b6a51b4613aa5be0bd68df544a1a24f511fdf87cf41ac67451392885c249f220b2eb668c2e4c120e1fc705b387b945742169cbc68c2af4b8421e3504a085cd2e1a31fff0f97543463c760b9b21a893042fea30ab10be757d463e124f910b8453d46c6a21f08bba8c5a4caea316b105588768a8ea308010644859243de21f310aed8f15c10816351b92890d463e7a3fbebea8cfefc3e7a4c1105cd82b6c3c761fc73a289c9443e1217090400832243ffe7651042087cc4f32216490bb88347aeca3080106448268416e208f10b2485b5c3d920ad0b928c767417b60c3b0f4d8316c144e1e67320853146123a169cba28c76742d36085b0f4d8316c18ce0d273208521462ee27710b828c364c85220d630b298297412062685063553e4610020c8906789bc42cf230801064482e4cf322084105b8833c487221648b1c8c31041081439184e485a743dca6d918f9987c729b230c3b30c88316c19fa1e670f495e64619121f090b8487cc42c9208a90b4e586463b3a0bdb061d87a6c18b60a270f338337415fa1e92a348c76742d36085b0f4d8316c18ce0d27137287a4a85231e631fdf5f2462e1a3880ae48c34344e696c918b339304419fa1e92aa48c20041912096705b387d9c3d360b9b062d82f6c3b360d3b0f8485c24de2308410fb89dc463e621648ab88c298c7f7d6711864485a6c3b361e9b05cd82f6c3c7653118f8485c2419621f710b2457446180a16850f82832147f7e0943067585bac3f660c730b0d8206c3d5e0d93053185e8c2e2629a905775384618c61fa33f705584619e20840b308c322417261e3b0b5d8241c3f8e0b670fa9878943c3a27410f728b5d42c914c118ece8789c2cce6411866e87a4c187a1692ac08c33743d360a26a408c32542b3a0bc712d585f1a80230ca30f5885a4c3e121e67062d830eaafc309f90b9285be28fc31e9b05ed5ef8610661652adf0c30bcdbc16be186a18bd5c2dd60c73040d82c4c157a46411b825b7863c2e162f23705d78612061652aaf0c7ecc3f9609b4a2f0d2a843fba46411b698204c13861da50b9282a944efd7ee1bb8092202bdc35c2104a187cd419d6) (ReplayFast.packedGroup 6 0x677937bc82bc419e274d9042085a6c3b36085b338887a6c17360c5b05ed87aec14f61707042382f1c18ce1787069387c242fd2169d066e828c43d92082d0f9e9a0e48d2215b50f618774c14aa0af50bac87f3cb5b20a8f0457828bc155e0d2f049785f3c3b9e0a050b0a828e416061f851fdf97de63dd25c48b7bcd99e411ad4f7986c98586c11363b28b3bcc76742e126d592c0882f6ad6f30bef0596877bae6f308890f79832ac3f12081d04e6575e610020ae3067887a4c10820cfd2cbc9c5e2f2f309c5057c565e684f20c88b4bcc29fc165a0b7eb8bcc20043f06088d0b238251c3d361f9b0b4d8271c104e31deb33cc200419125279042093ae43d9273590f84549e62d3672f104cd509e62d361d9b0f4d82e6c17b61707042385e1c3e120a550f648ce92d0f30b930fa998b6416ce74d905cd8c202ff730b5f066f82cb42dbd4fb9b9f49c344c5720c39051c9eee68d72505905c9976e43ca64d990fb19f3c478ea0bceaedcd36e4e4b16db9943a9e6629b7346b936ac8235c100266b90ee782f3c9d7208410b4d8766c3d360b9b0f5d8d8042fd24a48a75cc200419e209a12fac59ae61a221dcea35cc7cc43e1217db0acd85cec11ae16110ee458ae610024d390f4087cc43e120bdb0bed87f6c18761e9b0acd82e6c18b609c705138259c2e760ce70f2387f1c3cce3785239c95ce617261e53366851ce63b3a0b930fa9877244f0a63393e9c83372c6730d2318e087f4afa7366312e9cc2b8c9b223f24a69cc2e4cf3320c0d282c904e43ca64d990fb190224116251398f849a8243fb54139b92c9b564151e1e170557968e461020af105cd8771cbab15a39ba6c98b6411a608af065b908e2c4731fed2bf8508e6105e6c38be1cc56e490b20af8b61cddb6413aa7209241c9a0e416460b2f3dac834bad07324a10ece520e610020c8905c982b8c19e21693042082c8c3ba6169b04cd8766c2f9e0d2f0f4d8566c17360bdb0f5d829ec2c0e170704238301c2f0e1f090bf487b9414aa15b50f6485d641a4a0af50ee787d64125e1f85169b57b661082169d11e085a6aedb372090f17833f43d260ba32a2456b66100208412dac82b8c8d221e2eb16cc2e4cb4321f5306588259c8fc21f08ba6cc2e4c11621f0905ed85f6c3d36159b047d8259c3df617390fa985c8c18f15f5985688236c2db61e9b0fcd8271c104e22a4bdacc2c54739d5b598400821045ad21ef0b9acc2f6c3fb61e9b05cd8271cbab31fc711525b56610020b930b8482f6c3fb60c3b0f4d82e6c18b6169b06a382b1c138e09670fe38799c10821f530b4e87c7415c66a590b4982c8c13196a59857182b543c5972598ece83374144e16270f138349c3d36159b05cd8316c17b60bc70ae3878ec10b64408a42cca6442f1570599782878d2a0b31d9d0b2e9366498320d233bcc9c8242d257799bc8c8c7043fa63ca504738339c15ce1e9b0acd82e6c147617a70bed9d5c4ca321f08a6ccc2e4c3ca65a090599834ccfc117999840087674172632ef15b08f9543dca08411bc287c242e1208b106588268411e20cf11c408567417360bc70be3856ec3c4e0ba7043387a6c2b361fbb06bd8201c2cf648990b2e9304416660be2a44cc767417260cdd115085fa45baa1dd30bac8794c2d324d890fde916228e33080106338599c3cce1e9b05cd8316c2d360adb061d8210466220ad0a68cd04c41a49751985858252c7dbd65198b8493e4417c5791984008319c3cce1e9b062d85a6c2f4e0c3b042085c2419e208f105f15d86619fa1e930b3e8319c3d360b26ad0cc767417261f53260c8259c16ce165d0f4d82e6c2b4e2dd4a60cc200417261f5304b38359c16ce1e9b0acd82e6c17b61fa70ecd8c204982217092b0882f8a9fd315d1051b5dfa617821654abf4c348c15fa0992a3f4c31f415697be98fd9831cc2c3616eb11a05cfa63ffe6ea90f8482f6c2fb61fdb0f4d8566c17360a270b9d87bec118e0ce73d74856943e5e37850606820bc155e0a8f27745bba615aa0860a774c28bc196e46d13374c235c2e1a1e2ebd74c2a3cf8d272e9386852ba63db21e98b974cde14181a4ce9051c877243b9e0d11046b533a6d1d209e50af2877943e3e0bdf0bef9c1a2d1d30d93287482d0c42ad50e9aeb4822241b261e8505c28217c3b926cd123b4985a43d3d47699a4685c4c3d866ba90fe985bbc14f20ae90f2c8f4342b5d5d69b2b4833dc8da20b3f3e48858dacad31dc9366885f8411a65d891774959a4bcd2616986ba87f4c3d862156af34c25dc8da20a3f3e4885f5aacd31fff0b018350c15d608731a46828ac175617130b3a82f0c3bd97c698fff877dc12be0bff0f7f820fc6f0a0c0d3684828e42cde79a9059b5c1a68f521f5f0ee485f84ef520b030ed7834442bad77a986a1829d44fd20aeaa3d4c2434f7530b5f2dd4d70843c696ba98ece87b0c3f8617c30fe98567c1806174d06a18c54419d60cdd0fd987cf45f2179a9868887722b3531dc30be19762293531713058985f0cebe161a98fff878343d7e2eab051b5baa619120a310f98822c419621ec9386887abc92527929068294ca4c952612904f282f9419be1fc30b898e644109964a986c987ffc16861f43046187e4c14fe17130ff58206c10e60c730fc587cac175616eb0adc821343f1a16a505f687ed418ea0d42a994c364c3bfa087f0fe185c4c10360c730b758310c181a24cf0b1b5e4a6103e1fef0f77984a292531e6905b48e9d41a9d6129a2648235c499e0b0d0b86968a42b4a0d050b77826dcb7c209eead14df324eb926ac90f9285a942f9e6c290b8987f0c1a5d6c298bf587fac10360c1b0fd9821cc18e60a730f798262c18d6161b044d87e2c2dd617cb052e8310c2c02088906c99b7243d2e163f051f87e243f8609030adc8594c1a721e6334045b7261aaa4e410b9a5d726173a72c90b529fb243bde09ef0af782f0c1a2a26510b01907263c823b18bf64c5f0c2e261feb040d821cc18e61f8b0b7582ee43bba0c42b564c32dcebe22c8cb964d8b242f862156b164c77bc1786))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f630f4982c746dc15e358fff960d43dfe1d9d0ada82c74a46a0d4d0f91833746dc21f630f49548d63b3a1fff3faa87efc3ec630ef066e87afc63820af5059e9e0d6147a0992ac1ac3414fdc20b9d35f08340cbb11603585c9942242d3a0c0d069985cccbeaa7f55272a96f54f7ab0a390ee756f5611125dd522ea87c04110217890b2b9b7843d2d5dd584f287c7c17be17df0b6f8e73c16bd45d5a46a987542b3e15af054f8db5c161a1ed6b0eadf354161a6ad5276a89d5c149d4ed5865b91b84ec620b3f04f79eb56691a0d0524d45ab5617fe0a7f0f9f829bc103e0d0519eb5f356166e74d5053f8dcdc3e7d74d58547858dc196e46e10b1f827bc1a0a2134a46ac5d3c3c7e1d9f05bf85ddc8da17f5598f787672beab1d9d04a683534e34a0b3d0f499c944f6ab17bd0eec8235c10020b0d0568831543d021650beaad3ee4d90a77153868929549caa0cb10f848be1417b617db0f4d8566c1a8e173b0f838231c3b4e0d8d1dcf539568caa177f0f1f85ab4177d4655b52a832fc165a167eb52ac22b476a94a55a3ca911548d2a1d9f05bf99154e0aa0c0d1bc287c24499e0836b22ac30e4b729445584af82ffcef2a7055061c92e52e0ab60550b8697c52c0ab2b610ace87b94178e1e9b04b398e52ef2b0c0d1bc29a9243e1147958658912543e115b958bb794e54106d4b95867782cdca72b170d170b58e5610020c89224a87c242e121f310458832c43d9260953d4a96d64134241950f575c6562d6a0cb5051e85952832b469505df8247c17de1fc30f0290a5411a66544a34ac5cb41a5d7a9585c98c204144a0b9b0fa98771c3f8e6630a14ac2e4c3ea61f330b4e8209c3f3616db056897c52892b0bdb0fed87a6c173609c70fe3998c4d9a160958aff835fc2e5a087eaf8ac7f5c166e172d041b5dc563e9a730528d29679419e20af12d0a9d8543dca70d13f0a87cc43e1217db0fed8566c1736173b046387f1cf3ca08010ee485a741782082d05e682534b8297e15a12298a9492496e158f559efa413557615848397114173646158f9887f6c3e115a158b238791c3d360b9b0b4d828ec3fb64f910f845705658ea090d36f282e4c3f061f53249287cc43e120bdb0bed87f6c10761e9b0acd82e6c3f3608fb0b9d82a9c3b4e0ce70fe38361c2e721dc90b4e87c445b0a1fcd28a28260c2b461fd2b6f2c2e4c3ca642450f98944e2cbcb263706c9517963b8615d2bcf2ca6946f0959e58fc185c2417b617db0fed820ec3d36159b05cd87e6c2d36165b0bad876ec3f760d7b047d857ec100e0d47056385a9c2f4e173b0f7d87c1c118e1da706738241c3c8e1fc706c387b942d8a70d11bc283034a4ca5739249287cc43b9208910b088223410021d9d05c987d4c924a1e810f98831443b920bc10f88877042d327e650f1694514156a098d066e85d342f7a15bd0f5182f6416724d18bf32c76743f061f55066e82e0c94ca0d250f8c87fe4167216a3053c52996104a089905ec5499610021d9d05c987e0c17460b330fa98234c2d3a17ed0ee685f34df4a1f310ee4822442c220bc1044682ad4a28a310cb7d2c2004108267a504ea96a92cf4b1d9d38d291914948a764536d2833742bc60a7d0692821842f2208d6b6d2c76742cba1de30412966941872404906c95669616de096f0b56833bae34b0cb11dcf5469612ce54910f4d833c417b61708b752c200411ce0ce70f4d8566c2d3617db1a4056a96ee4a62a50b8485f6c58f65ca4b152c200419e2082d2f6c5729610021d9d05ed85f6c107637850f4d8566c3f36090d0b4d87c1c1b0e0841046a9451419ba16550ede82ad2ee4b1fff05c6832c43b5a1f0917c2856ac2fb61fdb0b86859cc2b360b9b050d8231c3f8e169d0ee682cdc1a9a1ec30f518b3543c254925840082e4cc68a170905ed85f6c3fb6083b0f4d8566c17361f9b0b4d8596c3f760d7b047d857ec100e0b8705638271c164e16a704b385cec3df61f0706238231c3b4e0ce7056d8791c3f8e08a7042087d4c9f8a57c53ae253f163ffe7bc50f7f55f166f0a170d059b9ef163b3a1fff33a29d7141a7e16ad0fdf832c4fe8a0cdd056a85c74125975c58400876743f0637850b4e93b143b920cb12f8282b543b420cdd05688c544c48a088ca762c200419121d9d0fc187b24de8a16993c6297c1415aa1da10fd08337417060bd90692904c4167216a30fe9834f414f178c59dcf85734fe8a225f0f5185d343fa60b75062a5fd1662a20aa30ba65bd163f060c91068882232ae8b0d550efa59d1611aa5f050496832c4e68a1dc8a5a2c7a5419b973458b8e9c51465dd6345840087ffc19e208410ecd99c44173669450f9759516f28a348d0f095e5161b260863131b5a51671026e4538a2c5c3411ad51458ece8c544156a0c3d041e897aadc8b1eaf3522878baec8b0bff053f85ab43e7d464584af8567c2d5a0a9eb522c5ab41a5d4a458aff82cfc2d5a087eb122c7c0c6749424585c982ccce8895c4584008581c65020906ba22c2004172643850b8482f6c3fb61e9b05cd85a6c158e0adb04838791c3f8e08410f7287ccc125a1da1046a85a74b70b1fff0fc1828dc15a209d1058887c32870b0801064487ffc19e208410b4d8266cce221e9b0acd91a1411b60bdb0b0382f1c3eb61fcd0f8487b943d921e250b4e8594415a20a36a342c200417265f050f4d82f6c2c0e17090f72833c43e664c8504205b216e20a70d0a642c266c2f3667110acd87e6c2d8e174710525a21610020c670f3387a6c18b6169b061d8d202be0b08010b4d8351c158e084104c6833c43c597b058ece82b8cf2325505066e5cc16144e1e27069387a6c17360c5b05ed878ec10b65f50aa82c348cef321692a282c2e4c3fb6725105cd82ccc4cc171058ece82e4cdb720c0d240287cc43e120bdb0bed87f6c18761e9b0acd82e6c18b609c705138259c2e760ce70f2387f1c3cce57390fa998ce43b92169d066e85844ba721f1ca402c2e4ca0b267f90f29936643ec67cf1204487b9411621f333d0459fe610020c890ece82e4cd0f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010ece821042f427194a3cec20043d021fc11faa832d43daa1f71057893e4468fa3a54aecec364c1a5e092f0be78bb7c691a1fc33ccec594c10c61e12b4cec95d41725499d8f0287f3ae33b1eb30f575467687e20c88b0cec32242ee208251ad457a7610020c890b24828ec2c761e9b0acd87b6c2bb617b10f4087bc2e53b09030ae954a762b8e409d0f7250a76b13a0c890b24828ec2c761e9b0acd85fec178e15c7244e56276191208a9304e5227617261eb1231882b12c13b2935184f502762d3a7f1db6c882e4abe3b0c250ef15bc762c4a22dea78ec2e4c17a60d4cab8ec322410921e493fc682acc2d661eb3065282694174a1fa5043292134e1a2451d0f575d476191209c90ae4990b28a3b724d36e6980b4115e701d2e0e9f8742cae51ed0f9f5f8763c5e088906c987ffca3da16e104f085e24131216530f0d821cc3c56086b0bfa82fd412aa161cae0ec2a042d021ef715c0826dc2c36091b0fd9831cc2f16166b3bf65c07611621f0905ed87f6cbbda1e9b05cd8259ca6d977ed86448767469c63a8b0f6185f7414ba1f3d066e977b43e121f3104e494162bbdb0bdb0bed87f6c18761e9b0acd82e6c18b60967067387f1c3cce7d6ca8f6d6ab4b2da1f0905ed85f6c3fb60c3b0f4d8566c17360c5b0bad835ec1a8e09670f838231c19ce0adb0fe38799c1b1a7d6d0557832243b3a0b9333b68253416461f230b4e9b3443ea60cdd053285724df1270cd0b999ed543d25676d841782cbc1a5e0b2d046b82c3461de092ea9b6c2e4c168a172329165f5b63b3a0b93341c85a4c19ba70cd18e0914144bd61f52acb6c222419121d9d06c9828c43e6208b10658827243d925059066e87cf48b5a486d06c287e3c3e3e16ef3e3687b0cd07247190f6b5f1b62b72178b0fc598f343f6608730586831ac15d61e9f3436d8f0414b9486d86c982e4c8b5a16530b0d8246c3f660c730bc5859aca75a75ad0f6188a84d0720b9b36688794ce41153ad85c787bbc17de1def35bc829741a2a39cebad6c2ee43cd26bcd1b05516b61b261fff05a187d0c1186081f053f9a5e42b72084b0525831cc2ce617ab045587e34109a161505f656ab619121d9d06c982e4ca34a76153896828c43e6208b10658827243d92505934428337415c668390f49902243d861dd305de8794cbe0a67790f4d87ec415e25d79046d82f1c15a2169d0b4885fb4105e4d2d0ba18230c103e7c39058f534b611120d930b298786c163608730b398202c3be635deb896c7c2417b617db0fed830ec3d36159b05cd8316c2d36173b06738791c3f8e1e6716ba988b43dc9522dab9c87d4ac45b080105c985a74d9a21f33319c9e794ac226778b216c7c242fb61fdb0acd82e6c2e761fc716ba87722c05b0c8905c98289c2c4e73050f4d8566c17b6160705e38571c87221f08b5e6c27942bca1f1f3fdc96ea2c79b178b0fd98586c3dae2024b6e6c2434ed9a0a270b138789c1a4e1e9b0acd82e6c18b60bdb0b0382f1c2b8e1e3b042d87c24cf221708bb66d9d3417b617db0fed820ec18764d910f4d8566c17361f9b062d8271c12ce173b0f838241c3f8e0d870f339c3343dca524d0f9890332e19b0b9306628c1142d3940cd864482e4c1392169d3668834ccf60a6630b3a6c32243b3a1f090b8487cc4196209c9282c8337419fa454d0f4d85c1c3d0e0c670b2a91fa43d25454d840082e4c2d360a3b04e393e4410820ba10bd0959342d3a1f1d0b99834ccec31564d8be387f1c2b360b9b0f838261c2caa0ab4b926d4224db71524d84008767417260a65059987d4cafd20cdd341c831f419fa0b23055a9dfa43b91484d860698134e1a1504d8b9187d4ac09b508936dc9de52ff1b0c8905c987ffcfaaa1785053282724168a1f45066285724df121f0905ed85f6c3fb6083b061d87a6c2b360b9b0fcd8316c2d36175b051d835ec170e0d4705638271c144e09670f738296c2e761f0706238231c3b4e0adb0f2387f1c1b0e1e670fa9820ccacea09d53246828e410de0cd70b8694222c91b1fff344683034a1124fe8b446c2e4c3ffe430d270685e7cde1a169d069993642de1b1fff0bcf8257c2dde2d750682836343b3e64f51a468567c3f86172d0b8950c3617261fff0b7f829bc103e508916ba85a74121a0d8d05bf834cc2b7e4d910581993d417fe0a7f068285cb449ad4e0d85c992034a1122d750b4e85c341b1a0d3326c88fe64c9ea0a8f0b1b97c54b01a1df70bbb85adc136e348d1bb283414722d580d859b9eb5415ad480d8fff82bfc3f2e08f705678777c10de17ef04008767417261fff0ada8d2349aea1eff0682926a4b1ea1f6f2e7a87d34f9ea1dad05c687f0c131a1e1305d199bd43d7e56f524da8360c2e660cdd061682a5411aa0af50420834f4184156f5868685742cdeb0d9305818350c19d60aeb0fd9821cc2c361f1b24048594af9eb32e904d5573d63ffe0d8d04bf85cb43f7e64f584a6835343d2a09a2ac7ac22241b2638c116e087e2412861dc504c8833ac3dd61fb3053985a2c2c56161b056585b642ca60c650ee1820a43c261ff50b5e8233411421754a6bac20043b3a1f8326c887d8c19ba31c1057e8264c167a173d057a83084156a1eb50420832343b420ad0ab3ac76743ffe4f350fa68b5d415fe16ff0fcb823dc159e179f0eef821bc2fde0d3f051c934d4ff6a58350f7f8238c3d2672510ade85ef43bb25ab50fb75fed63ffe50b50f7f85ab41a0a1fbf0ece87ffc3f0615b51a469e6d43ede5b85052896ad42ba20ba304f187c343c260cdd05ca87b0c2e9979b58fff9c6d4756a0a36a4dacbd7c100171b58400876743f060a8d0f8682b442f2208410bca85d3415ea0c21069e8268ab56b08010fc187d6441625b8505288594419d616910ae88768413421fb30f86824b43f96162b0eda85fb4136a17f4a85ac7ffc2fc608e33faa82e34dc2a0baca79ac7ffc1b1a6035057f85bfc3f2e08f7056785e7c3bbe097f043785fbc1a7e0a393a9a934d6181a61a8ba9ac76743ffe5e35045682cb43dfe1fbf06a687c8c19ba) (ReplayFast.packedGroup 6 0x7502b351c7674172608e305719e7f2d5471d9d05c987c8c164662a3866e87d8c3ea57ca38ece8789c2cce1e9304c982b8c770164a38444831ac2cd61fb306398232c2be623d1142c5828e100217c10ee45fc8e111265e516e093f0c12861f89067587bac13221fb3053985c2c2d160acb056c831942c8a0c98ae91dd7843c856d238eeb85c342ebd75238b7582a6c3c864a090b01822f414b969238444831ac14d6166b0fd9821cc18e608cb067587a2c2be61f0b06328790c3f12243104c882b62944708890f7987fcc3f120c7105945f08e11120d93061c8d6045b825449067587e2418661fb3063882644574970238b9182c8c2f9e0d2f0b9887ab42c2a25c4a7e1c5e946d1a23d0abe1c298469c967c386018310a8f8708b9049c5ef0e19120b930b2485ec41a760c5b0fb387d4c16461e4caee1c32243c76177b0b24858943f2217d8a2e1db7c4dde179c386338799c3d360c5b0b4d828ec18765f50a0e1c2224108a1f89050e9a024bf061e63356159b0ea34a2800a361c33ec13f61739043c5ab0e47a20c71063282ca43d2240830af4834c4197217f10530825042eaa1fdd0efa8580c136968c3b0c18c4d4173609db0fed85ec43e117f43852e97d0e10321ef904de87c841ae1574385c9878ec1a760b9b062d88a843ece504cb9a1c24e4fd060cf90b90835c2fa871d9d05c99cc14a34a6df10fa985c242e460bdb0bed830ec3d36159b062d823ec3df61e670b9c8264cd0723a35043c5590e3b3a0b930bf687fb4165e730528d29b7c4c3061f530b849bbc42e8a172305ed85f6c18760ae30f4d8566c18b60cdd047d87bec3cce17391dcb8264aff0777830f8457e0e18d60a5d0f3193de2ef077db1064455e0e1912309f065885922f707358111f48e0aad7071639046b52e0e1b260a330b198250c430209ccbec1d5c74179e6d838412986743dca170910f08241a8b07388105cd87f6c9c056983865d9260e3d366d88b8c1c7b8c98215183b7419b20ac30767111c9a9d1f2fd0715c5057c57a0e3f861e12b741c32242d3a091d0b24832c4ea3a7f44bd41c7f6cdc055a8385a38331cb9054a8385ed85f6c3d36159b06a38231cb9070d8d05a65b20e10021fff05c687ac471021ea30ed685d343fa60a7904ea820843cea0c54a041c242c2c961e19047c5bc0e2e2609dd06215dc0e174a5c02ab81c7fc43b4a0c08a381ccba419e57b0385829f80ab60774510400832249822725105cd85c243e121e3b065885ac4ea07164905b882102ca071d9d3afe9a40c968a1eb4b481c20047eaa75fd04ca85ad482070cd504205f80e5dd251211ff45b80ea8064e038f84832c47d3d5603bafe8264acc075403124a8bb84b0055a0386c985e4c1a062a3505215480e3eaa08d5066e8365410815c038432880942c363269180b5500e100209610bb082102f0070b9b2c01c789c2cce73fca401cbb843c4d70038f138599c80056003967b828ea8007088539fe5fff61b260a53042b833dc690a39a511e859ff610023ee13dfec798416c20840b5fec7ecc3ee62ce4b9fec7674ebfa6c9104c985ad43d6a0c7d059e83372ebfb26e50ece557f616261713063188612f3fb0cdd069187d4ad3fb17311ad3527f62fee16050fe7547f6fdfa090f055682efafdfb172d04d68343addfb170d15b053bf619123a9f1c4082e6c3b3609db0fed8219c3e1217091f4f995f410020c8905c99b2249efa1f711d9a85dc4115217b104ce857042f8e159b0ffd9bdf43ca60bd3341c82f8adefb291f056253df619120b930b24828ec2c761e9b0acd82f1c2b8e099d0416834cc3e39437dba2e9a5f4181a388105cd8766c3fb6797cb2bec7b9473aa2e8cbcbecf6dc2c1a0bd6b4bec7abc92fb1eb32f1e82e34bcfa0a8f313e951f2bcfb0c89338892974e8f9767d86aa87fd2acfb0d93067582bac3f6608730b0d87c6c2ca6090322f2589f6165e08ad0f175f1f63e7e08ad05bf5b1f6167e08ad06bf5d1f64b020800aa3ec2abce27a487ca23ec27942bca1f1f05ef9eea290fb1e2f0517820bc80f9607dbf8e87b9280fb0c8935de87ac43e120bdb0f4d828ec2c92750906a29ef54fc796bbdbf1e99774115e0c39051c8235c196e17cf245e8c27cea1220df05cd85aec10f6177b0fe38269cc37a22df04d7586f6118a3d8d041983474179e0d930fc8998443d523a370fd885dc4188664bd0b298240c3b861e1f0b5f85c4c2cc609550bf587ecc6d3d64bd8b0d8ec0c3f66091f0bf596772917b08010644859241476163b0f1d87a6c2b360b9b06ad8236c17b6160705e382dec2b8e1d9b0f8485c242d62084106788268417420ad10548964f4813a15d93c9ec29643dc9593d86b785dbcf3ba59dcb89ec5694105e1e2f05179f8f6196e46d0af1ec364c196e443d05a185d0c3e861f3f053f9d9142c261feb060d821cc14e61f2b0be5824dcc9ba15bf0b0a821342c821f34a21ed4374151e0a2f0417878bc9bba080106449cf74b1ba1e9b05ed87c242e121f710678859243c760b9b0ecd9fd44108173dd8f9c963743d361edb05ed977763e120c410bd8537769caa08af22ee99776c9ba08d6a2eed3b741a5d79dd84aa90772b3bb0d930b8982c4c722e1dc330eec7e8c57d141dd860d829cc2f966edd848a878d29dbb0b2f296e85c4c1626092f0fd18318c12aa1615382c8db4aa5bb0c1b053985f2c44ca5cdd84a0825543c694cdd8b10878843df154dda7088b232c9bb0b0d17a75137612065d88bc6ec2b7419b958dd8644828ec1976735d0b24543762b4a0d050f0282a3c105e0a2f06449057417361e3b0b5d85924e6ba4e5536f0878bae6bb08010ece87dc4123a1709377882f6c3d360c8706a382b1c2f4e098d0516831f4a2ba1da10b6a545763d5227412f8e5057610021d9b0fed87c242e126a5d272a833c415e20841055882bbad4bb6de12dc45297617b61fdb0f4d82e6c14761fc72e2ed31442c916c5d928b826e298bb170d17a75d17610020c8938a28e20417361d9b0eed87f6c2d0e09870f8485c248f3a084105b88ae5a9f3b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f0b859785cb4ae17348d240559c2eea160cf10fb88210458ea1649051d858ec3d36159b05ed8576c150e479d0f845d42e6f0a1708aa85c20043b3a1eb5290185ad2b2170c8905c9833b42f7e159d064a82f1c2f8e1e9b0acd8289c188e24d5138d5982e2b3a0bc70f4d8289cb1e56a0b8b88878e45d2256f4a905cb354160a580aa105c7c2475220b11048885ec47ec2519caa05c20042e123a9106788a412b017499d1e8085fda901717130ae182f0cbb11600b8644858ec188e16490f64833d29fe715f316e08cd44482d67f3863485fda8fe7168523395efce18d65bf38fd987dccdfc54bf39e32878bae7e736f5048954fce3b3a0b930f9182c8c4d495df384c39600adbe77ca305cd82d9c15ce5ef3189a517ce121a48031c408fb84173609873879547ce172609930f4982c8c60895ef3864482e4c3c3a091d0fa985924164625eabd79c2e543c995af3864a87932d5e70b930ed9826cc3ea552f38ace8b0842de942f392b787a4af9e71f850632573ce1b260ceb0b7587ecc18e6161b040d9e672f1e70c7116d2563ce192a24d52408523ce190a7f82b879c20043b3a1eb50b5a82a542d2a4103066e53dce12c609cd0f1985aac18e60a9abdb9d500c121a3ee0b5b9c222419920b490bc654dce19121e3b213150dcea7465062beb9ca4342c555d738bf685a72dae7092905fa535ce3efa447cbab9c24c42dda178cb2b9deff41001457384f68574af2e71f450b24565ce19661eb304d282e9410ca20250b0d82c6c3f6616730fb982fcc3be662730f17519ce7dc26602bd39c2f1c3f8e1e9b05cd828ec3fb64a12b139c30bc2d5e0caf0b1787abc196e0ab7048b85cbc2d1e0d6d33748235c14d27da30542822142d0a17cf0fe785fdcdfc60889063089c0417361d9b04c38789cca060d2f0b988202418e21f89052085bb42d914db3a4c1828eaeb670b030b21556ce2e1a7da2b2d9c78ec10f6177b0fe38269cde3a1648b8d9c2754145e0a8f37599c342fd670bdb069d9284add674853041c830e4147217a50fd287c942d4a15a5046b832dc156e082f048b830bc2e5e16af065785a3c2c5e1dcf05349c34c18c25533053085fdc2d0a1f05064287abc3f9e17cf38b18ec0cda666edd06c98355414ba0c6b0b20879043f66178b0bf58d02c7aea0b12b699c580c3c2a17c320e4554ce14c20d930bfb9fb4c98661eaf38b191c4c1a5e16150f1a8355414ba0c6b0b3587ecc18e617eb048d85c4c162615c30fe18594c2f9e1fa3043182cbc3f9e0c6d3789530ce2f66176d2b8e9bf4c14ba1f3d06aa9bb742b960bcb0fd9831cc2c36089b0b759a94adfa70d9305c9831ac2cd61fb3063985e2c2b960ceb048d9bb7412aa0b2f0621831042c821e4128d28300c12066ea50b29820cc3ea608c53ec19f50c2f9e0bb90f6187f4afda70add0b0187854ada617b32d6955b4e3d5e4713069787904ac255ad38bb695c743b3a0c410b2087904f6c61e3504aa82cbce60a6885066e9a0e415c61ec32e2485f3c194645c2b869dfd4c2c061e153db187cd2fea752630ae582f2c2f966e130fd9831cc14e61eaf0f79858ac18d6161b044d85bac15e617b3052e87cf492a60a090b04822242c6222410b14830a4ecf9495386c985fdc2eda168535299668c3b36745105cd82e8c188609030b29878cc2fda3134b529c364cae3a0c4304818594c10660c41260c82314fb061fcf0f31878cc2fda1fed2b219a30c165d4853865b9fc4c18c24c933a4982e7415ba16030f0a878d4156e082f048b830bc2e5e16af065785a3c2c5e08d70530829a42fee0c410b20829043c82499310128586c3f660ceb23b15264e3b3a0d43067582bac3f6608730f79831ac113617f3051582eac12d609550fee82cbc3d860c6d22f087abc2f66168539829a21469414c93841797082e927082f2849880942c36091b0fd9831cc19d6166b35895424e122a1e352049c35547f7d7f1384179c38abe270bb50b215bc4ea0c63d0115928a002ae270c0b04658982a8e27096d283182ecca4256b13b1e0829741aaa6edca989c236c15b61e9b05cd828ec3fb673a2a689c7d1c118e1e9b0acd85a6c147617db0be393f8a922721e10f845c44e11120c43067587ecc3de61ff31aef5b84eb84215a538b15d84e17461692ab09c580cd425661386aa82974f427160306215684e2c0644dcb509c2f0c76314a1384b69ce8ae42724f9046d5484e10021d9d14008259c16ce1f670f4d82e6c18b60bdb0fa38569c1a761f090b4795e0c3d6217e5060a8797413461e4cb7f1c34c42c114fe38400832242e121f093cc895a8af7c70b230ba656f8e2c4a1f91048e9a60c3d5153e385c982d9c15ce55e30fa982314164667c30fe95578e1b26083335315178e19121e3b043d85dec120e1dc704d38c4d4ddc616490b128f37addc70c89042487d14c0f956e38444832241b260b930516878b4123a1e1d05d1859243ea61e49046987e24d0121652ba71c238c3c3a0c2cb271c2d9c15ce50e306215638e61120888b471c791c111a3880b871d7084a4c550e386c982e4c180609030b29820cc7b1a1f53053282c8c3fa54763b1e0824baf6c70bcb063985bac18854b63a6b19818c3f661f730ae582984bac716090fa087cd29ac70a61299082f2c2f960c73053985bac18366f02a4b1daa8c3d2571638ae582f2c2f961fb30639829cc18d6161b0b758306c16264a6306c985e8cd4c775e106215298ede060a5cb931d5c7486f95263848a87cd2c4c7799104205098ea7121648be31c32242e221ed10fc8856d42c921f450ee48567419ea1f7506418293414a95063ab8e925f2c0c7162b063591c8417e95fa38f0e8789411c608b2bbd1ca4342c9557a3bd818fefcb84209430b9a85bac157a2044b9d1d5e0c3e1153a3ab8e9d172c7470b9b0ecd9668afb4767fd124a9e00c4e014da3840082d9c5fce0b9b05b0879846cd159a3840085984a34549a3945082e54513151a386b082102c3470885054282bbafd470ca31cc657a8e3d2666a304c953a8e3d266aa304c955a8e1962) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8905e38209c3d361f9b051d85b6ce2961648b61dd9f6c71020b9b05a387b1c2cce162f0f5785a3c3b3a1fcf0be79776c3dc671830b49859741946098d2d0d8cc92cfb77ddb04af85834b8420a6135c587cd42efe0b150bd6859fafbb7086d2eedc20bc165e0a6135c55d76e100209a118705976e3c2e0917055b9a76ab3b7168505845a76eca360839061c828e42f4a1fa50b1785a3c2e5e0caf2e4d9ca6c185e0801065b82f3c105e16af0ee785c44e6b67e5b0f5795d6c97361e9b0b4d9668c108217f70bc887b442db61f9b04139912c165e160d04aa85cd4b5960d2f0f3685672aeb7080104e0835842fee484b0697879b4a1d5735b8400832242b660bb314009d32cdbd609670bb387d9c19421f91216587a6c3f360c5b04e08211c3f0e0d3b35255f96e1002479b06b087b042fee538b0be783514c4b61ed10b4885834e49655e125b15896e3b3a0b93046d8336c2db61e9b0acd87e6c144e09670b3d8341c2eb20c830541833743ea60d830f1287b94583a3a9505978787413c6322ca3cdd2e6c3d36169b0b0694e6a973708db05e39066aa737080104449668c108217f705109358ce4961fb306b987f2c2c560c6b04da8297496c65745049483642833708010f68832841082169b0ecd87a6c17360b3b0b838211c3c7617873e315ca6e185e16af3125903ac50026c9aae4dc318499356c9bb44d8773a993716af3a8d82f3c185e1dcf192b8bf9cd13717110ae88d22c11b60cdb0f4d8566c14760b870b9d8311c2b6a0801064482e4c3eea1e9d067a82a0c3ea60d1d0b2487d143b921fc105269e9aaea370bcf06178da5aca37172f04179706af2370801058885674104e452b0fcd827042db60841065087b42dc371693068c9fa8aec371d9d3e518238cbf4615bd26085686e3b3a1e1d0471830b43d260bbd26085086e15ca7feb14005706e8bd60cb3057285eccccd60c61340d85edc97d60d5eb40dc5a3ca036162f3ff55406ee7d67beb25f5877faffd70c8904b387d9c560a1e9b062d8236c1a76464abdf5dcfac500217ff25f5c583493d573eb857b827dc500163eb8fc187dd4a2961774aef5c32c43b916deb85c99668c3b3616af06578b0928bd77ceb063098bac185e71eaa4f5dfbac8c8171eb8b17832bc2d1e16af2f755fbae3d667b8aaf75cfb8471020b9b0fed9852c16ca1f650b069708414c217f72a0597374165d62ebbed5951aa85d759a32fa85f3aeccd620250b0d8246c3f660c730ae5859ac2c1a1735299091c8291d731c110c888a82a1d7452b0ace583ae3c7a2190a075c2f1c104e1e9b0fcd85b6c9e55776b8ace82f1c2f8e1fc7041387a6c2b360b9b0fcd85a6c14760c470fed85b6cb3461775067a9284c2f2a0b110fb291cac13a1696b8400876742fca0815060a879742eea1f750f2685c444321766bacd185abc7dc1666b8b069b6acbdc17a6b85888574411b60cdb0f4d8566c170e1f070623856d43b3a0b1120658e312a8d71e1719f295eace33a6fab0efb85cdc12da542aa835c364c2e260b132afe8570cc3b96fab8f579ee2c2c1a4640abd5c303cae26095f04b6831b43f661eb30acf8767c18d6288b2afe5f6ae13e2082f3ad55b6ae1aaa2ae90b9a5d6ae151e0d932e55831743bfa0857067b85e7410a60b3f2b55857fc3cda087f0b068590c14c278caab55c7accfffa3485057585bac10e60c730af5833cc10360a61184285c4ab9571e1726555b2ae17d20a78a655c2abccf96742b0f17592ae141a570aa255c200419120b930b4d828ec197609672395821042c921f530b788ed029e5709d10ae8824441622472b84008acdc19115b2b866287722d65716f31e4a957f2e6570801064482444138216c13115914ac3d3a091d0f0e964ac2c91452b85e3895a42f8d592b85c9958ac3d360b8704b3856d43ea61f7506628291c3b921f9b045d558ae17260b3b04239292c3b921f87066287e6c2ece1f52b115c28ec12761e9b0fcd8211c3f0e3d90ba15c2984c855542bbdc5835dac857682b0b40877dcee065fcab415dbf2cff96402b0bd69ae2c2efd402bbbe5859faff971eb32fe5c5834af456fcb841f858349ae577cba6259be2c3d5d67cb8f36821b4dd967ccaade5c3194148a3fa0a5e5c5af4123173cb85208590410120a710fc485bb45d896dcb84b89972a9b97086511e88e694899565cbb8e588094899616eb0639833cc839571cb8b0d87ecc3ee641cb859882022fd97092f2f65c7834dd656ecb8530878ba9d970a85044285f3cd3fa1fcea365c7eec1af6558aad65c572c2f961fb3053987bcc15e6448aa165d112c10017ccb8f179332c2c1a61a0a665dae2c177d74cb85728a004e4261ed0a265c2834128578cb867585bac3f660c730f79833cc891560cb85069537281970a55049e833d2be97734b138d5bd2e2b3a0bc70fe387a6c1736169b05138261ccae658f2a5a5c5bf41169734b862394d2e5682159cb1a5c2cc47bd2754b0b8982f0c63d20a5cbaa5c31ac2cd61fb3063987dcc2be63ee8b4a5d852c7dc2758ab8a5c2c442da1514b8b8887a0ac2970c890ace8e3a4178e08270f4d87e6c147616db2325c27442ba20b9111d85a92e2c924a4b8ada8e312e4971f730ae59758ac497096717f387a6c56b55c4b842c82d042f314c4b843288094d7fa161ab225c21b42b39444b86709e12e10823b0104ad5a12e3f227972a425d412cd7fa1ef2a825d122c15e60a730be58583444c96f8babc585c4c16623de8abc5c2f0c65e20b3118f45ee2e2c1a38b124055ae2e2c1a095528d05ce2eb1c60a08a9c5cf1ec2e261dc32df98ba2abb170d2f0f17859b47101758bb2b9878baab1716990aec5962e11121dc306228240c2ba609ed28985c62e750a17f6a8c5cc02c3c823c7aa0c5c2834125d7e8bbc4593172bd170c850f8485c24156208b128ce87a6c11b61edb0b8387a1c99160b9b0ecd8d2d49f3a5c8b857282d9484154c8b8f1d82d9c91e628011f2a5122e47a22ce4bc45c339450022f850b848b3dc12cd508b864482e4c3c761fc7162087db41939) (ReplayFast.packedGroup 6 0xac904648580c3e2a1674b20bc22241b260b250ee282f143f1245730b295405e11121fe326239df9c18ca1dc5351387e22efcf0d930b6982914a89147e784448364c3c2663e7059287714178a4626b1f3cb214979608d8bef3c364c16061f851a348a6a45f9555e79c4082e6c130e421b33059ab9ad3cf0d930fff9f3d489961dad06758598c3f661e130b0d8770c2ca615c5311c51b9e2c725346bd73c2004ce160c88b573c20043b3a388122f98fb8490060b9b04c382d1c3d8e614b04c687d948f0e51fd27b3833747eaa1dbd05de85a543c5a08410b7882684820d4f67840087674107a0a3d065a8235410820911297952d9e19ca66c2b9b3c33945002096705b387d9c3d360b9b062d9facaeacf50a706598339415ca28010bd98259c16ce1f670f4d82e6c18b608db05ed87a1c2e4e1d9b069d9b19c181a4a670eeb9d5ec9a4d4a678b479499ae4cf1ec91e175499ef8ce08d73abd9d62af8cf08d72e33dffac83156c678557832dc115e5067061c858bcd0ce47a70f175a19e13aa168f2bd39aa9aa0cf082f37d38775ceaf66d2326935be9e2d1e5ba733d395e9ecae608d6b3d3dee9c8f4f487b046b5ee9eeb160bd6add3d969c13e251a524799284cbb4e757b2ad39b29abb4f0b37056b87f5c1a0a4f0aaad3c5c34fd1565a78bfb87abc160a51a705309ec0ceb424320a8d3d069c3c5d61a78ade82e0a834f52a71a469684caf8e171306a182bac10e60a2b05d59091cd54f66e9046b8ead4179d52a7be53824342e1a17d6be53c235cffd6092eb653c593c2c1e0cbf28d29d5c491e64a130b0f827bc2c7e0a0527855429e878e08d6b053c7a6c1ab540a7845287a9411121fff06088bee413d208c1052e859d41a921da9041487f243fea1ebd0b6c50c9e15960a730f758250ada4f1e451fc85349e10021d9d0fc185f943fca1e5d05ae92d2c2ebd49278bb8830943bf15127864887d143b9141278ee282b62fc4f45f324019d7f2dc4f088906c983194138a15c52313c7e242ca609ed394e5a89e142216310b645c89e3d8a0c65052285914f8467f22ae13c5c8412316c278f5485922984f0c8906a287b942c4a08250b2485ce42b620c78a413c789c2cce5602a813c2c1470620808a013c2e6c2cce09930f498228c2e4621a4abe3c7accae1567c79ae8829728f8f08a30b9198a8ab78f0d033df85af1e10021d9d0bf287f94196a175ea1e3dd5ec2d1e5dc7865b9b71e155e162f2ae35d71e3ec228c4aae3d151c180a1f650f1785c34c68e08af041794b1ce3167c9105cd8766cd29638ef236385fdc3e0a1fcea363c24bcb18e0c39051c82f3c435a1dcea963d9ff4f9220b9b0ecd8261c3c4e694b25a3824bc9e8e1eaf3fa39631e89960a0d1a46833ac7ebe17130fd9981eafe8f2c1d20c5966a442ad4f4784429d7f4ca061fcf2a85834bc165e4dcb36e552d1e18720bcf29a3cc95c2b3963478457820bcd2965e46aea3c590c2c060b03052e820646d81654784b89c72a8a8f5b7b20a3820e418721e2f38a3c5c34179e67fd17cb5051e9af66246bf23c5c34cff95e47acb9824badc8f0c8933889d1f417b61e9b051d832ec2c9216250fc882474ff75524786819ef82c48f5f870f175091e620a4c472e23c250414821674a623c364c15a665e525408d1a2888f08010644828ec2c921f910f68824442e2208410b5091b2abf0f170d33fe820bce70d77879c4082e6c3b367a82a3c3dbd2c71020b9b04ed87f6cb91573878f57822bc3d6652870b8985fac10361fb3063987bcc2c360ccb0b759132c1b26092f37a58e204d4160d2f05cd8773c13b61fdb34a58b794b91617f711e88290cb40616533f0388142a50f1ec32d03824bc90063ee122f99bd2c71026a0b069782e6c3b9e0bc30ae187f0c13b61fdb04fd8261c2f9e5e8b0bfb9a52c16ca2de53d039f81cba0e2631052e88f4418d6166b0fd9831cc12362238ae83c200419121d9d0f9e83374152a163d065a829e41882084105d88768410924107b51d85672fc0f08890592829142b32220504c887e246ba23018bd03c89247d715a07b7bd85fdc141a7d731a469132cc95660cb26e58da34b3525a130589833ac15d616eb0f7582cbc2f9e1fb30439831cc14e6090b0b4587eac2c3617f305a5828ac17560cf30565947ec60aa2de51882997ec751a0a4514ef8c064643209910f108f42acbf7088906c98319468d21dc50b298cf743f1151fb864487ffcddfa42fb063285b14451a1ee517a28db4c168a2e91055e8592413a20bc90b48858743fe942fb844485e14751a1ee532f28a77cbb124a81043182f743f9e1675041282324179e301904a28264413327b82b7bdc2834c95659a906979762c2f9e1eb1248956dee9af61e2f0b8687abc59aa499d058285fdce3162ee11e80535eeab661e2ebabdc2754155e487ab2bdc2c347101457b85c9828ec2c760d3b0f4d8566c18b6160704f387d9c3dca761b187a539ee161a3ee117f9559ee3dc66e1b38c1519ee19121e3b0b24909ec184a17711ec68338c96e1427b86a29d422f8f70d83049996c0ad8f70c89056d878ec120e5dc30b2487e442c4a793d0568521ee115e507ab83dc2a94b895507ba9dd9c342c0f70a6304318db4aff771f710f5457eee11b616db0f4d87e6c12ce0d0723dddabcc3dc97bbb86448766c40aa0b9b04248bed2a7770a6926dd83034161a1e173759824ba9b775ebb0f0b9fb2aab770c8904f885db4ae3a3b7f17c28e2049dfa0b9b0f948766cc0061648af5dc76d4cbb60c050ad282e94156e0c2f065785abcfe760ae50bd9856cc1766162f0400832241726172f0fa982d9c17361d9b245d857843bc274caa45dd02ecc17625dea85dc2c142fed60bb8b479668a8177168f3ff55fcee2e5e663b048b9d4ec1a0a162f299d85a3c8676388105cd85f3c7a02499ca99dc5a3cecd6433b8636825b42c1a0d2f1b9b82cbaea77168f0f5785db471023ee105cd87f6c9c76162f2cd19937416ca540b0597858346e6d4e3b8b179668c9c060d2eb31dc5fdc160a160504829b0ead477))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7566a957c7df4115a7566a157dd4bc3cfa16af048b87674172658af046e82d4c2ea6418eac57c58bcc15e168f0b9790d3c3c5d60af8fbe8e3bc2d1e172f3b9782c3411ad772f8ace82f1c2f8e1fc70f4d8566c17360d4705138259c118e166706c6830bc3d5e496338c75d4be19120b930f0b97f3c3eda08ed067685e5c119e0ccf04ef8577c3efe08ff04a9879fc2d3a0bc70be387f1c3d36159b05cd85a6c188e08c7055387f6c130e402f049f950bc161a0c36aa17c30dceaf6518f0456833fc2d0a718f0f8487c8c2c9a63eaa017c2434a806590aafe7c2004191246cf0bc087e042bc21de105f0831242c2e1697052b8795c172e4dcf04cb83254121a37a0a6e7c2f9c161a757b0ace8e204115a17c7041382e6c12ae159b0fcd8599c2d0a0c47055385b6c19ea1ed10f1c923aa8d9f0b932ca78213c189e089f064f8297c3cbe0d5305cf90d3c2d3e54cf05868275aa99f159d05e385f1c3f8e1e9b0acd82e6c170e0d4706238231c154e1fdb06c695d3ca31e09d6aba7c275ceaf608ad06af85a14e31e1f090f91859342b6a63eaa1a7c24342b3a0bc70fe387a6c1736169b05138261ca80658f2aca7d213ca89e514f0b179d93aa29f1d9d05c98330c2d8608bf2d7982434daed764fa327859a4d49e0a4ea327c5a3ce49e0b5f3527c2434f6e6468eb927dd59c989e0c050b42878bcf6e6719d331b5313e3c5e090d3bc35513e3b3a0b930ffe8200c2e7e090d2fa55213e3b3a09d5202782374831d404f8547828bc2d5e538f0eeb82c34caf6159d05cd85f1c198e159b062382a9cd2d5538f8b479d59ceb1e698f24c796a3c9b1f35d5059b5d63e2d0a08d705869463c8b05798f8597822b43d5d698fbe3e82ffa931f6c7d0aff5c63ef5e622a0a8c7c2c347caa59a2a0c7c767417261f5d0ffe8200c3c6e0b0d3bb559a3ea6220c88a347c9c94cc157a8f8f6085fa2b51f0b933abd95c3c195e1eaf0bfb85a3c115a16ad2cd182cbc1a5e169b0ecd8fb843d360b9b0fa882cec178e1e3b05b3895d4fe1f0c89189a824742c920cc52ef555c3e2d1e0caf065b87abc2fee082f0f59822b42d5a160d3bd19f3d4165e0d2f2ffb90dcca34a67113a3e82d945bca305505ed85f6c3fb620b116e08dd94864e1e9b0acd82e6c19d60aeb0f75828ec3df61f0704638339c3f8e38810fd9821cc14e60b0d0b45858ac1456160b049782c0cbfae699d04699460ccbca2cd50be782f14f9e55ff7860287d942cca0c850f8285f3c3f9e4bf7049782c34c2954bf784449132cfae6368d067582bac2dd61eeb0fd9821cc18e60a730bb98242c2e16168b04c5831ac16d6161b044d825ac3e360acb2e7b9b9dcb56e0c652cdb820a43f92767d0ffa829745c1615d50b0185f0c3fb95cf786c9822942b8a658b0b29553de2b5a487ab27bc767417261f8305a387b1c3e4e16670f49830f43dfa0d5d05de878b4125a098d0f0e82c8c680947778b498599c17366b778fe39912a96ef67113a3e5cdde135a57c6a9bbc364c141a4dcb3f9185e4cf8456d77a9a58231a9aef0c890b4d8766c3d360b9b046d878ec13a272670ae85c5de10020c890b4d828ecea057e778fb8833c44f096e778444832143e0a0bcf0f1785f3c3f9e647704818311466021dc30ae9827b4976e1f88ae3bc20043b361fdb042085ac41a1164778400832241b2616530431878cca89217ed0f248c4d417360c410ecd821042d3a0bc70f4d828ec19763fd50b245aede550a3716a5dbc222410521fc90be487fd4ecfa15d5204982d54810675190b01824e43fc647d6acdbc22241b261f8906a493adc2f2609030ae987f8cbe8636d2a75bc364c2ca65cf304319cd0c2f867f42ad5bc22241b265cb70fc487914108a165304319cd0ab96f088905448264415b216d9064c87fa410321645190c95122916f1d9d0fc19869aa16f08010ecd87f6c9426309f0b8487c241476163b0b5887a6c2b36084105e382dec2b8e5d36a99bc5ecc96ce7367272a5f4de95061f08ae9bd02745d696d37b2d9832229a6f1d9b0eed87f6c2e12519d1d9a8cb943d361ef106ad8236c2f224137854882b42fc6f08252b3d578de3b3a0ca306a288a842c7a46c2b31bc2754dfae3d613e1b568de3db60bdb247987c24f32217b0b11bc5ddc3e5a0d76be1bd9ba43d5e47f30bfb960dc17361fc72ec59912cffad58378ecd8261c3c4e75fd32819542c806f0d2f3febc7cb4165d5fd791e89029adfaf73d7041c830e4147271453deb51f5e2bd21fdcbdebc235c179e1dcf26d18a05ae7af66e921eb82834ec2d43d7bb0b876d4105e08890557832dc115e348d1b469335cca2e17f704d688f44899608d716f2833ac15d630550fd9821cc864e0b0339138242c2e16168b0b0d85fcc17561f1b332b9405c1322641713f25335e1b261fff378b82ab4135a23d10597834bc7dc26c5714008259c3ece1e9b062d8236c1a7644cb3eb99aa9c11ae0ceb057587bac13a21fb30439829cc2d22090b0b8585a2c3f560c6b0b0d85fcc14560bab0f8d82b2c8c2e6657064c91f9c70564127066c8bec42f26161d330b82972ccaf088905819405c3c2664172de585b643f127f230b5e82874b84e7112b62bc2e4cbb160b9b0add827ec130e1e272a859132c11ae0ceb057587bac5e2e2b61237387ecc10e60a7305e78242c2e16168b04c5831ac2c3617f30fc5828ac17561f1b05659185c3f9e6897160e85f3c9d2e1f53041982894cbca1ee5048185e141a8a0c650ee79405cc82d4e978644876743d4617450ace87b94178e17c70413830943d36159b0fcd828ec19ce16db0b2487f4c2ba224cf0b08820f41a226caab44bdf79c193247e70ff18770ca89265e5042288142de2f17f7268b94e8c3e0a0c850fe785f3c962e0b8d34f352c5e1a5e5e8304318298cbb3a0aed0622959f489954d17a5b39cd9c9e160d2eb28bc322415ca1f651f2a9de1c1a5e4f0b3d739d42c3d0e0cf10fb887a6c58ea3840bb0bc24bcabce08d6b30bc7af43fe94617844487b14e44e0c65064c82b6411b20991040c87e2414ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8481848b82add71032ee1290576206dfae7566cc40cfb84a805e881853499ff351032c41051d878ec1a761e9b05cd8316c18ce1e270fb397a8b01033ee135bb995cc173609870f139d7f4aa15cf019c4082e6c3b3609870f13995ccca05e701b31b9d59b4e031f7d2a7b71c0616422f14c380c76743c3a08e304598360c77020a92d580d009da601cb018f498264cbd466aa31f7274c06a1163880c980c7eec10f60c7b0f4d82e6c3f360bdb05e38766c12764fe32d1b7340610020a7b0b3d87a6c2b36169b051d85f6c2f8e6262c280c5cb57201f90185818790b72030d930fe1a240332031fed0f197a40619120ba90fd48592312032b1739f97c4063dba16dd05dc7440619126d830bb8823c4118a16493fbf878ec17365708cf00cb2541a5dee01a8d29cc14f3865ea2c700c2e343c2e0c2f06579877ce6ce78bf5c00879f43efa16350fea8e3bd8802413f055782a3c196e08af25bb85c243e124bf3059787ec4196216b10535879ace2ee0873053987a6c15560b2b063385a343d260ba30f66710062bfe09cf38ef82cdb7003e801045782a3c93bde8018bf185a148b0653133d39822bc151e75670bea830d4155e08d70586832dc3b3a1fff0417824bcb87e0b2f23bf82e942e4a0aa504a1833ac15d61fb30439831ac2c360a2b05d5825ace9fe5b03200887cf42cba17cf052e828142c061fcf397f83104b88e0a410f208c2043bda2fb905cd8792460aa467b0ee75cbfe11a6082333b887f7417361ee929b98c154ae3974ff8ece8364c3f060ba3311c8594c11a67f7f0fe7828142f9e1eb1215f5fdfe19c616e310d294fcc983216b10fca9f4da8eff507f0b8487c243f620a31065885ac43d6271770be787a6c18ce5e7f04d2880942c361e1b048d87ecc10e60c730bc582aac1a56168d389f921fabcff0d9304a1833ac15d61fb30439824ac2c361f8b051585a34a8fe1653041987fb497064f730fe785dc4ebde6d88aa3fc240c188a487f05d19cde413da5c46a43fc5a4c3d8629c6a83fc2e4c17b617db061d87a6c2b360c5b04b38231c3cce5a3f16f28c1546eca2dc105818590c19d60aeb0f7587ecc10e60a730b45858ac2c36089b051587c6c2c160acb10129029cf57e65e50469859143ea60c650f629905c3f9e1ec314225eafe1726083305e287fb43ea61e3305919d84a857f0ca30f8492a0c1076413f051e87e6c3b7a08a70f7e5e2fe151e69df0bf185a148b067a73046b82c34cc7e1e7d0bbe835f4115e0aaf065b8297414d61e6b0439829cc15560b2b0b46904fc96ee17090f8482cbc3f620cb10b5882554e2ee1e9b063387a4ce27f0ba30b4e85fb41399413f85ed830ec3d360c5b05138259c3cce4ea2b31fdd59ce7be0aaf351f568feae3a783eb51fc20bcb87e0b2f049782554b8427c3f848a834d2b87f1fff0fa682eb43d561fb30b0d88094f9e9783f864482f6c2fb61fdb0f4d8566c17360a3b06a382d6c2c920d8d106f9d42497be16b138bb91cac4dea4136a5efd3c74a6e573df86c987ffc3bfa0bfd0b21833ac2dd61fb30639858ac13560bad04aa975cc3be969df84579277e11ae71df982882abcb51d61dfb86f95b7c50020b6705cd8766cedbf59a3046b55b7e11ae66dfacd19f37c3b361e1d149a5ab7e3b3a0b23115085a4c147a1dcd0f265f37e172659a30b4d8766c7dc21e9b05cd87d4416761e3b05b39fc3c3ea570df854795d7c19ca168521579a97cd6be30512d47983baaebf08af392f9ad7c2f6642af39af5ad7e17fe698f2fb75cd7e98be59a306b085a6c13361d9b0bcd87a6c2b360b9b0fcd82f6c2e0e1f4705e385c9c18ce0bbb05bd877ec3d4e1fa70f1d821ec16ce3881057d85d1c19a20d8d3b375a97e2bfe498f2fb75c97ef8be17b30ad982ecc935d7c5fa15795dbcc1de4c5fbf8f9017c10026aef189a8782415420b9b3e7782d1c198e09c11c4c5017e10020c8905c987e0c833e1e09055087ca4f9de09c13ecf8c4d417360cc73df187d4cc53e0966becfc7e0cc53e1d9d06a38289c12ce1ee706c69907c17360cc70b3396a0cf4de6aa31ad25067e9d3e59db0fed82e6cc83d4e9f840087e0c2d621eb13e7785a8419426c9f049287aa41976629f8f4d8591c178e088d04ce5b27e1726313505cd833ec17f608670b3382ce4924e409f059187d4c6782169ca04fda0e455dd7f1f84008322417261f83348f834742d5208a9320f82e6c3fb60cfb05fd8219c2cce0b090b5887ac4f9de0b390b50877e4453e0b230fa99707c12cd691f86448767417261f83220f87ccc1a66641f05cd8776c3fb61667260887a4c2d2617bd06518e634e83e0b0906588592414765c1f8f4d8591c178e3e20ba0fc200415421ef0b20fc7e0cd1c5441f840082e4cebde5bef2ced82a84f9de09c1367782c8c3ea6096705b387a6c17361f4705a3836349b5d5bef85c982f6c2fb61e9b0acd8351c12ce08c706c69b7be3ea60b2306a65d7be19121d9d065885ac43d621649051d878ec1a761e9b05cd8316c3db617070fa38319c168e1f6728f983634f7860a3d062a5abbe191252ef26d985922a5df0cb10b4e8d3bc16117cef84009e12c11c16cef84008322417260ac104e096a0c17361e3b0f9d82d9c2c925b2b0fa9583bedede16bf2957876fabedf1f7d3ab35bdbe166e1f7d26c79bacaaedf59a306b085a6c13361d9b0bcd87a6c2b360b9b0fcd82f6c2e0e1f4705e385c9c18ce0bbb05bd877ec3d4e1fa70f1d821ec16ce3881057d85d1c19a20d8d3b378c144b51d766fa53787824f4de0c5504a65e9be3b3a1f233c1a82d3294df0c890ece87e0cb3b60cb10b2485a74a6e651f30b548f37c1a3a0b230f4c85e0cd0721e4d051e832243f060d610b3087bf418aa1e9304c982f8c19460b3926d79676c196216490b4e85674184a49270554833442fb21f18a6d7c7824129975af8644832c42d624f910b2491cac3d5169afa9dd878da935f4eaf39b38317c2cbe0b9f06af87df4115a76aea757c30bcad5d76afa9dd8275aad5f0b930fa982d9c17361d9b2cd18f9449b1e) (ReplayFast.packedGroup 6 0x87e1860695c2bf7c30b6d0bfb6ef86eaf60d56edf0c5fac3fd61fb3043985c2c15160a992e256cf861b265a0351f08594bc7c31e21048c68f863f460bc54c8060f863c2216f104206f78618e208110fc4677863efa75670ad685ab4b51e1fd6faf0c3554ae8a5f13069a657862fc60cb761e082e6c3c761f3b0f3d8241c3c8e1fc705b382b9c2bce84a106338299c3cce1e9b0acd8316c2d3608fb0afd8351c158e0a2704dd87bec3e0e08c7061dbc5843cfa0ab70f0b830bc155e082f046b82c3485d61e2f06448364c1726177d06be822bc145e092f0bfb8f19418d60a6b0b35879ac3f6608730639829cc3ee6178b0ae585cac19d609eb05f58326c2be6091b059588f44404a1e8d0530b8d8410720c39051c87c942d4a15a505e78773d96c20b8d55b085f3db4421f531ec68c4d411a608c50b12820942fda16530511859243f9e1e33362eaaa841af20a310bf86ad8619464c26e5b0e1684da6ecf8116ba9bd1414621dc8f1b0c22241b2689610f218300c12060b030b298773c10663d8d36f985b14131a85a1069785854eae609350fc487954941256e305b187ec416621605060462587f2023054f8b0c785c185e80615dd0820e418720a390bd287e942b4a08d704448322417260b0d2175822bc3c5e0aaf0417824bce3660bcf0ee785fdd0b42f86106308c4d4123a1e1d0b2487d4c7b1a1e4916baaaa84104a0a310fe7bf284c9c60ceb0b7587ecc18e61ef306798f453e8c30889067585bac3f660c730f79833cde9421f88fc30cc4d419120b93048e87874bde616490fa9b36845aea6f4555508220c949209b10bf46018610020c8905c987f4410620c31053b85bdc2bee1e77058482d5c3e6e53bb0f5682ddc626a1e1d36f76ee86155e0a2f3ab3ace843c5e08d72175829842fedb3a18457820bc11ae0b0d2175878bd8b4217f70f56824141a5e17cf6d10b368619120b930fa98c4d42e8a091d0b24856c55541c5a1dcd0a16861a5e1ead0bfb6e68610020c8905c9b68843ea63135059182474bde61649060185f4c3c92a4a15a5087734179aaaa10518826c42b620841059c85fdc3b3a092f2e109372c122ad2a1069a87f3c1aaa1ff9052e85c64f1b9aaa184009ef8c3b927f4505e083153a543fca110129132c6d1a16eb3c7988903f943161b058d87ecc2ce61f730ef985fc418e22240fa50c78c42fe1b4a18400879341a9a315151e06928618d66ca10b35612863c2e0ab70417878bc185eb6215850822bc145e0aaf48106c286172608af051782abc1a5e75670f5685fdd16420839061c828e411ae0bcf0ee7a68847b1a6d370fa982994ae3a6f451b0098ce4b3460d614a1085a6c3ba61e9b541062c8619121d9d046b82c34125e5c2169108585418c273057700af8843d860c3d3351a20843e7a699d0b9193145324217cf0b2482814ae3a1fcf0f3282bc496e19921864485c8c98a217cf0b2495c7460aa08d1058187e146eca642d052e828c4bef1be21864482e4c2d26942104718c7043ea625eb2e2e6d8863b3a0b936d1087d4c626a0b232f79947cc107a9420ed10c787462699a218ece8238cbf461e930b49856f4187a8820e910c27c51c020d2f0b0a834d41aaa842110129024c89960add0b0182bac10e6096b4a10a9084d339942184c99a0e51041a4218f6185c8d0d0184218b0d8246c3f660c730675859acd0d9a8218f5d85fa5550188218ece87e0c19ba2b0b0f7e640861b260b930f3e92fcc3d2609932f51829ac2cd60ae3047187b8c2c4e09270439831cc3ea653f30fe78566c3f360c9b0af98246c11a616c70ba3880942ca6169d04c6857142f9a082d2b7168f063f820c54e1e0c766c3fb615bb0bdd82d1c198e1ec70f138599de8820839061c828e42f4a15a5051782add0b8308010f0b8235c3c5e0aaf06178773dcd8217f72cd187c242e12ee013a3e833c49f221e7d04c6821059a020a3b2b8e9686c3c221e9b4980b2a0411b616075d4079b0611ae08af061782f3c3b9e0b0d049782985c48275670f56834bcf9467e372f1bb9505d68282c15aa0ab3030583702304629ab7c454263391f8b85a735983080106448767417261f5304b38359c3ece1e9b0acd8316c11b60a7b0b238329c15760b7b0f53834ec916eaf41066e8c70576826f450f08835442c920841048e858945d6a1ea8d7a0c32243b3a1f830b2e85ef42d06bb4137a2835442c921fd90f9496f8b76830c890bac9a12c15a1eb418644876741726163d115085fa4e0461e115aa087d4c12ce1f670f4d8316c11b60b3b069d82b443f2216490fa29828b6a83761b0f0e9260c3dcde54184008767416a21f514ca087b042c7a17e8cca0c76759c82165d341c85ef42b7a702340a09d86c3c4a1de7141a87f6302830b930fc187d4c12cefa410f4d8329c2d05ce418ece82e4c19ba4c1118e08238da482fa410fa982315e501fa4184b38359c3d36159b053d82dec3d4e1759245b829943fb1d241840085a841131e2418ece879f478ca7ca30f498264c1a5e0ae30f5683374f7e608a30be77d1063b3ad3810f3e9f28c3d260993057187b8c19ba08a3051782abc115e08010644a3e043fa208310bf387edc3cee0b7705db856dcb3b63c65050287cdc3d5a173167c0c2984ea958f818f178f1942cd60c730af9820bd0f020a615dc061e063c2eeb815dc0c30bc2fee76df77007ae0613e223d10697927f42f9e1ead3df974e063c2edd810630878bc156e0a610400be6042feddd81855b828bc115e0aaf0f17820bc11ae0c2f72c0b6604878de58184008235c2fee59a37cc0c5c2419e26390ecc0c7ab411ae0b0d0497834bd13035c214f40880942c36091b0fd9831cc19d6166b048a834d41aaa686ccf40d132c15d6087304b5824541a6a4093056e8580c45421ec30651a1a063fba15e90be76ea06118a27550f7292ba415a1aa818f1c85d6395030b9328d287d4be5031d9d069198ce4132616e70b1e87e6c12f61758fe40c322412ce1f670f4d8316c178e0d3b177c632062fee08010634a120412c21761048b82adc5221)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b0b3587ecc10e60c7306758326c1236d87186c982f3c11ae092f33749f24417361d9b04c38789caa160b2f0506a8f84ba45ffb18400abec43b39dfb1840087675ef62afb18bf287f94da4628c4fbd8d9ba45f2e08d6ebd8f8244125d97b1846b82a3c2d5ef3b106068e2047dc20b9b0fed8261d1762168f1edb62ec62c1a6bc6f9d8c5a3d8762a3b1046f82c34472da3b1a73d824bb87631db50b17931754362f5b12b8ea22c419621e7d209f87c23eb63e9b105c694c4c9a267a7337239e0fd28621f090b8490a75a202e830f4d8db4dc17361d9b0fed85eec10ce16670f84b06c42e11a1b19f289c98b83639eb10fa6bb8052bc21e7d2add67ac705620a6543589d5c42ee208f1051d858ecae121e9b0acd8338cc5e186b1ed5897a741a8a4d36ed58c322417261f9105b8822a4ae126d890f4d835ec12ce2eef0fa982f4c813d82b1840098675e96216250fc882dc4bf7608410ae082b43e9630c8905c985924bd3a0a3b069d87a6c18b616070fb387b943c4a1f53204f8348cae8588b1864482124ae3a1e7d1f28bb805be628d31759882e6c8c2a3080ef98c3224168a0cc504e487c2417b617db0fed830ec3d36159b05cd8316c12ce1da70fe38799ce19a7f54f598c322417268d3105cd8776c3fb61e2705d387c242e12701d0f9887b243de25059275c8794c5ba9ad318baf9b48ceb8d8d318ee3b9244fe3a3134ea98c58bc3b9e4c5d0f17b2f443d5ebc31069785855a2620d450fa29b4dc173609db0fed97773a263823136c19b4dc43ee1fcf05cd8766c3fb615bb0bdd82d1c198e1ec70f138599d0b8217090597a78043f6209553abd879f41afa3c650f49831ac14d60ba30fd9821cc2b960d0b0f25824d43df24cdd0f0c608c6191208493ddc6f0c7f122b7d13d39a50c41a2230212b8e91ae48e321e7d28f9650c619126e473a84859241476163b0f4d8566c2c0e529cf418e20c4181a0a2f5fe8620c671023b7f17489d76c173609d10eed87e443de2fc910ace6ff462d1eafd145e8931743c5dafd184eab2f456fa2162f68686df4617260a390ee7858bc3d5e1f450462be244dc8e1f533e3d9b1ec173650b6e5e8c27555ea18bd1b6918d89be7a308891599b3e03a7a374e30ace87934178e0b2315e260f4619121ec90ed86f74618d6166b0fd9831cc19d6091b10129132beba308110b3a6d74611120a23371382115a9a1a5d1a26591c0cfae60ceb057587bac3f660873053987fcc3d961fcb044d85fcc3f16096b0565bfb45d1a20d92ff68c22241b260c6504e2857143f12f4610b29878c413da1e790b6482d043d71a6d184448322545a21649189a879241a2217ed0fc482b443b920c710b48828c42fe23269251168b46123a3134e168c222419120c6b0b3587ecc18e61f730af98c4d4123a16490f24b53463f120c714c68793462c36091b0fd9831cc19d6166b1e328250b31a30d310bf87a346164a0c4520e18594b11a3757b1e3282984f7e5d0d184b6a380321a31605048282bbb41a3cf81049895f0b01a3160505989d52b7ea352472e2577d461a5acb00cfa8c2414dfc5ef518fa6a57835ea317e30f5987df4151e0aaf0457a1d443ffe1f2f0b97bed430ea3a701046b7ed463c5eeb516da8c29a418d21756f5a8c30bddd220839061c828e42f4a1f25065785abc2c5e9e91055b8785c196e168f048b8200419121d9d05c987e0ceace16ad0bfb820bcf31e0d2f046b82f3c3b9ecc91336f939ec6d9a72630b06859941acac59161c8a9e442fda1e1d048e87d4d98a2a2510688878442c920841051d858ec3c760cf10f4d8566c173608e70f2d82dec3d4e1e27652882e0c10fa6ee8e528c76742fb21fd90b2c82c643fa60aa3066e6894619120ad1046d8336c3d36159b051d85cecbbd61648e628c200419120b930b4885e441aa208410b58a81442c920a3b0f1d87a6c17360a7b0b8387d1c11ce5c7705e6ad284129a1dd373c86814610021e490ee487cec11760b9b0fcd8331cb8ee097b0fd882f34e226094d0601b9e461042aa80d3c8c3224db121e9b051d832eceb5e169d0fe38209c17361f9b0fed85b6c1a12a5913f3b8c0842c91c3918b4d8766c3d360b9b059d8591c3c763135064482e4c3c3a091d0fa985924de8a7f0ed2c8f46441001c59184b382d9c3ece1e9b05cd8316c11b60b3b0b2382f1c3b360d3b50c8746463f221ea941f082b4343230801064485a74123a164937a2891333d230d2d7d487ba462fee0917055bbda431d232e910f687da462d5e1e170b1785835f5220d2d0b47a38056521fa91a9dd8235b75230d930535859ac10e60c73064d8246c73621652d948f0a44eace9de10b56b32443fadc291863f85ab4d35dfc9185e387f1c3d360b9b051d87f6ccd1dcc91940094cdcc7460b66da48c25c43d8a23510404792463c76090705b3ba4048f75f89184b382d9c3ece1e9b05cd8316c17b61d9b069d9668ce745d091859198ce52841e0918617abc44196616e50bd98f5851a22172f0f3e917cb5e238f110472a9c431e238b110b97917cc2fc61eb30f3ea34434e23508b598882e6c2fc61eb346888766c130e1e270f3e9c3cb1623172f3f1387abb6623508b05cd977cc3d5de31186449a8ec2c92600b04a8877237a23169b23f085c243e123e550572935db1a23172f051782a3c2c5ef911060282c142d1e0c2f46407e446185e168f608882addc221e9118f79857cc3f660c730bf5859ac2e260bc333e3784463c2ee6116c40704463c2efe10c088c31a53101fe11db0882addcc2275671f70bdf84cae6175704d687f5b6c230c95055ba9845cc230a69046b6984619121d9d1c409d59c7dc20b9b7bf0995cc130e0cc70bab82ab4106ef811140089f0412ce17670fb3824743d361f9b062d82cec108e0ca70fc3834ec2b6a1649138d87dd43d92174d2893983abf02308010644876741726159d240882f1c8a561e9b0560828ec12ce0841055087a84116a083d1e8c824743c3a16490fa987b243ba6174cfbf0d500db101b7e1864485a74178e1e9b051d832ecd84d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159d05e385f1c3d36159b051d82e1c12ce1ee70b9d8311c154e0ce70ada923ada1221775067a87d4c172a1751115083375c6226aa3068e896936253092f7b14b4c04173616677f14829851301fe298f3ead5c413260cad065185f3c120acb8944687d8a70b4250a71e32831ac2cd61fb30639833ac123620257c80768a7b6a2c02905b28c654d70608d7048b85fddf052388105cd8200419121d9b0fed9668c3e1217094a148ba442da2172904d0821043e6233c4ca14c200465de15c138bb9829c1521f82984008ea44ecd6657b1f708254412220b9b042087f6c2e120b712083780a671de0ab76014c245deb118029848badf23ff930ceb29f18e08529919fc98ae582f2c3f660c730b0d85baca7c5b7c985178785d4f920ab76cc469f262cca1685044282a1471de08d70f1782adc115e1dcf065b85f3c3f9e0b0d4468824bc195a1ead42d082cbd2392ddc99e32858d417aa0c6b0535859ac3f660873063987dcc16e61e2b0af9830057391f9c9c38087d4b73930889069885fc43f620c710fc4836443c921ff50bf6adf8323930a6152648222575920ceb057585bac3f660873063987bcc12e60cf305e59f0fc1aaa15d5052e857a41a6217f15ef0833037593091506c9a53243f660b6b0b0d9e84c14ba0d550621834d412061dcb0be58594c10e60a730f3187e2c2bd60af304de8288c1a626c5d04bc85fc3299315cb3309834d3499308890ece831ac2cd61fb3063987dcc19d615f3048d94f8c173609db04438331c2cce0c41069885fc43f620c710fc4879243b62b7e10ba6835343b9a0c55051e82a4b2e93082f05478785dd2920c0505d2828bc155e091775a4c364dba921dfd0bfe85bdc2c6e2565053482bad9b1208730f1c82a2ce0f60c6eeea4f9845dea2ed498597878bc156e08d766c482c34125e8961067587ecc18d64bf33ab3a7804195a95710bfb7a526155e0a2f0457832ddcc221e2f048b82adc11aea1498586824bd3f12088505428e3bc3f9e17cf65c4a2344195a1ead6a248e5057ba25c210530b7124156620250b0d8786c3f6608730675878ac10d6f249844487ffc2c861603052e83555ebc20d350b0e82ed4dae5dc49f2689132d4ba21eeb0f6294ddc14e608451846751261b2616351e32820d42efa0c6b0b3587ecc18e61f730465830ac13d6171b0af98246c404ab5d106228cc0412066e2704e282b4deba22240cfc4fbd45ec1230550581bae242fee95714f0097b2c78ca0c6b0b3587ecc18e60ceb048d880943c85eb8984f8b84235713a0d11e3272e2647a24dcb0af98cd4497e5d38984448364c66020c650b2982114ea461f88dec4c31c4f2f1dd8985429209d9c126c90d6c4c23955101cd89d8b882abdeb130a8f0517af82418720a390bd287c942b4a162f0417b66261912fa89046b85a3c179e08af0ee7b6a24125e17110586995ec9cf63ee105cd9d9acf23617f710468ba4414ca0d450f6885f3c3f2288d10b24832b50b42457b05977ea263b6aea896d44c235c2d1e4d7af544c27543c1a08af046b8785c2d1e0bcf065b8773d591217f76a989668c3b363ee105cdbbd448bc5ac8984f8bc225c2121d9d1c4082e6c198e1e270b33a22250b4275674468879f42f9e1e9304c9831f455c98889d78482e4be11308d770848e2041736088705a38331c2cce0b930b4782f3c3b9eab095784e1c24eace0cad05979f28d6a8236cd178b8318505821f52c384c79f56ae2099306568328d11a217ced584c7674131a85a151849d59c10aa1e7d059e8264b4613e1091c4082e6c198e1ec70b3385a3c179e1dcf44849d59d11a21e7d1e3285f3c3d2609930451835141946172310d28a43c1a5e1fcf0630a034312130b930656a1685a7a20b2ec884c32b51de1e1098b47bbd44165e0cad7d789d59b7c13082f0b1785a3dec124d7b046b738263b3a47c705c97d82613aa160d46f8822bc3c2e0cb77c048318594127567046ba1684ab76ef514f00728263cfa0d7d1e32831ac14d6166b0fd9821cc18e60ceb068587a2c19361f0b048d8809414c208d70bfbbb8045e9e0b0d0597824bdece297b105e77e0276fe208d77804bbd447dc2d0092cd1879f5dc01f009f004a7804eacdd0099c4098e8cab75e0099e32834bc165e9e01063587ecc2b96f7f11c408fb84173659a310577dfc6161a83f0dbf8c235d0b4275670f3e8f1941a5e17f70635859ac3f660c730fb98572c2be623d14fa8a03442f9e1fcf4ef882cbdbbe283f184978585412aa0934eef8c2c3556019df1f7a887b8c85e63880e6f8cfd84888d8df1cab8abbc4115e1e170bfb82984196ea9f14f78bbd4471020b9b046b9852d5ee1a9f18f3e8f19418d6166b0fd9831cc3ee615f311e8b4bc417363881046b82c35f5e19ef1bab3bbbc6195a0b2ed778c3185ede208d6c778dce2cea95f6f18f0bbf3c4161a08af7d789d59c2fee0cad45787ebc678ca17f70497831ac3f6615cb7978a2bc72bc20b2ef978c32b412aa2336e978c599d6ae2099306568328d3ea217cefe78c222471020b9b0ecd8276c168e0cc70f138599d81e275670f3e835f42efab57104c987a4c115e17f7065b8297416461f2306518869521a217cf3aa595f0c129288d0e078c22bc2fee0cad5ab8a6dc4f946cf7157b8e2604125dcf7184009e46c2b3a732b7e4085f1c1082159b05508311c19cee5710f89993db36e30c890ece82e4c1b1af5713c8d85674e31e0bc7059187c8c3d360cdd051d8259c3dce16496fa887d4c1a3a09251b707d5c7130216bedab8c79f4f9460b2ecab8c27c5a1a1e571840082e4c4542477724d18c704172a08e30b7a87d4c2b8283d10ba298ce362e3de710b4787abdfce28170d0b8c320597a21e96c0b8c28bd1ce1fe718b179f91c11adde718b4782a3dd4e20a2f0f57a39c797a21e2efb38c364c3c860b030481832642ca62ec105e287fb43c421e3304b182463d4e309d56fd8b49c5ff6217f7262e8235ba4e31eaf0f5982c143c2effb10417828bdce021e7d22f982abd18e208af7a38631c618720bcefa38c905c18d6) (ReplayFast.packedGroup 6 0x166d0617834bd0fc208d70534afd63feb30d6d0f576fd663d660b050697ba44447a2634b0630aed645bca30550597941ac2fd61fb30b0d8226d67c1bb5986c982e4c165e506b0bf587ecc2c36089b6a5487f3d22b2280170acb45652ab20bcf04128f95c2f0a0d450ba28773c3ea608330b298340db7c1955986c982e4c6faa418b59f0a8f843b9e165306a29724411a616db0fa987e6c144a3f44e8accd79c2f9d9159ae3395f1bc2b3518b160e68567f5221e2ee0acc5cc43f8617130ff5821cc3f1629c6f72cf7c655cb30d2d472c7396777c21676c72cc78bdf522757b0b1b75966185e1eaf603485ecda4b209f10530832b5cc22aa594578a22a354b30c05044282a143f9ed0690be774967b6a217f70b42a9aa5d692e918c12cc58bc196e8b991a4682add08b20caf048ba516411fe093f6a2cc35b57e319459e22cbea642d5e9f18e22cc34b5f3318459c42c8265c2e7e08bf049f832fd7e32cb997da8621663d5edb996bcca01643efe08ff058782db57e318059dfcc834b51331bf99fd4cb3e643e1e96990fb0878db9f339f19754c8223c3ec20d36ebccc322414920a570f2b8205c16daaa990fb082f9bb733cb99048b85abc195ebf18e5ccc34b593318b998f5982694174a086510128586c3f661f730f5782adc1112e59904cbb16641a5a086d1d12879b43c7e163f39e59122bcb330d6d048bb1667f532c69965f47e6671332fe993abdb26643d5e0d6d0f1772666160ace98c4ccec66523321eaed8ccc35b4dd663a24c8ccf2f45f6a26bb705b6942ec9015fe99d74c859b41ada1fd76b4c82cdb5d336eb305eb73a66e6ee0b131d16938447c2dd69985829cddb2d330caf5f8cbaa64117dc6998fbf823fd7e31fa998fff87e7c14be1e5f644c7aa662d5eaa99f04c820bc155e08af0fffb52643f4abc99044b8325c10eec8990fcf6f266e1a20ab705478785c145e0cb7048bb2fa3e933cf01311b85cdba9331fff5c4c830e43e5e0917061782add47d1b899848b8785ce1a2e899855bac265913317b704278227d7e31b0998547828bc196ecf18f04cc7ffccdd21f2ee04cc364c2ca60a2311f56fc662e5edf198617a7c6797d266e9678c6bc663cfab5e8e78cf5c643c5ebbe90facaa463ae3367f3438c878bdaf6281110bfb61c663b6ae9190bf1878bc2fee8d19060287d9419ca08d738c5b9c043cfa24170635829ac2cd61fb30439831cc19d60c9b048d94d1db0e18d19846b9c62d7a229919120b831ac3f660ceb0506a2584710221e12ad3664677102f7e0f48cce3bdcfd1a9198617822bc155e172f65f48235c14d2170d67f48301419cae88173809f2445e2e1e7d05cd917cc3b3609870f13824bcaa160b2f0506ae0643d5e7c376ec49c00cca0617cf0fe7834bc3d8a09710b98b30643d4a23d10f79827cc3f6608730bc585dac3c96e8695434823f398334ecb5a489951c3ee60cf3042287ecc18e669230f798332da711b8198bf18905c12fa0aad27f9ad7a418d60a6b0b3588f44583a1fb30439831ccf7e60ceb068587a2c19361f0b048dbd9c39fd3e7e90582ba205b1021e7d22f9b1fa3cfd31eaf53f4c5ecd7151c7e98582b62043cfaf470ddf4c58bdb7d30c2f76f485cbdcc228be8e5f4c7acd80d18be996f28235c179e66e917f38a0048dcda3e9841cb984411ae0bcf33748bf9c50027146f6f4c235c14d2170d32b985cbc7dc1b5e98444b65a41a5a1eaf120b825f4155a0a130609831ac14d6166b0f3587ecc10e60c73053987dcc2f1608cb0b8d8342c3c961e2b0435857cc12360b8b11e8a23a565d2167106388bc543f128ae93713832bc11ae0a690b57858bc7ca2092f3374ba204abcd8ae98592821145329b2e9fe7482c9415f21ef923e1878643c4217f0fe74c22241b261fff063285714138a16530b0e87e25c9d21e3114e385fc3c9d30889049c95f843c32c7010f10822842fe21f490ae98210c3fe988e98fac87b141112241705be826b418260c6b0535859ac3cd61fb30439831cc14e61e730f058232c2d960ceb0f458792c193615f30f858246c17160c657ab4824e44c420bf10638877c43f120a450464877a4198208950eda8235c14d20caf1f2885abc2c5e66e97440b61c3ead3088906c98cc04108a1f850b2987e2419321e33049482b63b2d308890f578905c16fa0c6b0b35879ac3f660c73053987dcc17e608cb0b95827ac2fd615f3048d82cac47a2926904b8831c43d1a1f890b189d52c1282ea690632b89a43c8a0ac90bc6be1a3d4d30d930592857142ef221cd0b2982b4c1225926996a982823c4d3088906c98905c18d60a6b0b3587ecc10e60c730fb98232c2fd61e4b0af98246c18ca330104228594c542e1f88fc34c364c2ca6092304318244bd0d3173178806a1a6197a0d630f7c621a699ba2f151d8b6c1a62c0af3d0e834dd59c72824dcb0656b712380d30cb3055982e9410ca20250b0d8786c12361fb30439831cc3ee615cb0675878ac10d6166b0f57beea6195e16af4954adaa413e2fda979d472ea614d223e57ac47cea611ae0a6936e399ba43c5e162f6780a0204806dfda984ea82985cc2275670656a9aa43eca1665044287f3c2c5e08d705978583542922e911f70a46a4179ef1a917f98db34125e75b30ee77c6a7e492092f3c8db37c32353a1a92ea3824bb43530c8930a585674178e1e9b051d9e46ce656472b0b2490b2ded53091d15706daa7755209d533f98e3bd4d53162f6c548235c181aa148dd54f6d4471de08d7655499ba5b451caa98400876742fca1fe556988283b25533c650b1792fcd795238ef3374ae2a3795366e9046bb62a414d2cf014040834bc165e1f2d2765752a612e20b312813792a63b3a0b930fc18774c3c7a1682dc54c245db153082f0f0bb68a413e2e6114454f00a43cca0b6518ca8235c60aa0a8f0517832dc115e9f293ed1878bb3e5309d54794824bc3c1ab128c794f4c0490060b9b0b33a8ca41a5e85a12853879f478ca0c6b0b3587ecc18e61f730af988f4414c29f51406885f3d56021fced194c76741726))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x825664287f3b230b08890644941ac47ea17eb050d87ecc2ce6098b0b2585bcc59cac1590be7824e41a8a1ee513fa820942c921fcf0f24bb213750bf28528358c02c143616730b798790459c9f285920b829ac73cac1d904398b0741a161e4b66427f21618c235e516728905cd655ec858fc48598d7b11cc858b31a21a3190b176d05b6b9214167e3e5150ac7921797a21eaed242c785c195e172f0b4782adc3ffe1f2f046b829a4122e0c2f051785abd81f20839061c828e42f4a1f250ad2858bc155ef7050f17baa6578729b0538c57dc1797a2fb050f57833942cca0d650b42a8c1471ddfb05e5e887abc2f66d988cd82c28bd59f20c050fb28239419ca166506b285a3c156ea305848b8235c2e5e70d10657830bc2c5eb50504ea85abd01f20c396df46d4163c5ecbd1045787abc110a0a850b57a03e418720a390bd287e943e4a16a50fe785f3c3b9e0bcf446887ab4195a85a10597a1fe5c00ae60504b38bc5c3d360c0d058682d443ea280290f91b2013cc0b160d7502828ec3d360bc74d02bd0142b399a0585a885673d40b08010644bf01416a217910fc887944c89608410b2485f1c2d82332efe02c20041912f4054748878441a2208417b5485923e80b1d9d05c982c343ea28029059187c8c11261f530f0eb20143d360a276e7c8c8b3900b08010f5d829ec194ee4a93d47aaa03c00b0b930b4d8266c3b36085b1f7087a6c2b360b9b062d8303416a20c6704f382d9c1a4e8029064982c8df39187f9a73d8db342c1a092f62c8ab7e42d361d9b0f4d82e6c11b60b3b0f1d829854da2c2d10f798f1943f66ffc94fe485754f87dadf9ce7cb77241726c1f948e48324c16461f530f0ea27e415a208db056d87a6c17360a270f738599d0e0189f98644878441a2244ab0b2487a6c178e4c50e0fcc28ec2c761e3b0f4d8566c173608db0f6d85c1c3e8e0c6704738279c3c4e0ad10f08a0f4575f20c9348e46ebe617268701657c87d4cfe8a0c54e57cc2e4c1476163b0f1d87a6c2b360b9b0fa38319c13ce1e273df1be723b9f30d83066e673e61002179131c86b3e7e1f20c39051c85a3c195e172f0fff87cbc156e0917647cb2f443d5e17b306178235c2d5ecba8e47cc78bc2d5ebbe8f87cc5a3c195e16af055b9c344122ec0f98b97a03e6151e0aaf0f0b822bc185edbb904ea832ddc6f20a2f69dcb2f4478ca1e7d0b358e3bc18e6091b1012858bc3d5e17b30b06a41e42fee1f4d063485db5da92a7e8f1bcc27c4145ec379e9dcb2f443cfa3c650bbe831ac14d6166b0f3587ecc10e60c730539879cc3ee60bf30f0585e2c119615cb0b95827ac3c9615f3048d82e2c47a220250530858bc3d5e17b36c3ca442508f20d2d051a87ab41726e6110597a41e411ae85a10b3282214150aa1490fe785f3da6022f1705cd8789c2cce82790632b02643d8a08d305e787d4d0e021e1d3d1887b9b04f3088906c982e4c164a0845062287e242ca60c71041985fc43ea608b9059182be417460a92c23cdefcd60d261a3483c761e6180a0905483c832b5c0f20d2f0f36a9fa4181aeb48c83ce1ee4165de0798b06b3ee42be28fb91a32877a4162a0cc1049a82b34d6e5cfb9859895c0b1f7315f11a3282c543fc20935369382b342c46084cc3dcc21b55b12b9b953f476ee6196e162f0f17828bda8b2f6d938cea70e43d5dd3b9848ba8ee411ade3b98f59a70e34773cab9065982acc3d660ba50432880942c361e1b048d87ecc10e60c730fb98572c19d61e2b0435859ac156ed9b8dcdcc30352bc1d9b9f0dc82a3ceaf60d2d386887abc3c2e0cb7061785cbdf751e1b9b868829a4151e1e170eceb3ae43eba0af70b9fb96643bfdceb9cb5cadae5feb2d4d8db5cf16643fbeb4d8cb5cc5edc18ee1f7704fb877dc2cee0d6d0b86af0e56872f4992ee372ae6196e0ab7065785cbdc97290b9060282a3ce1a21e177a5cb536597a2a2d90696858bc185e16af73f47d2e613aa94b9596c87abb297317e37e1c792e6181a1e1705479c3442e1a0b0d585cb2f4545b20d2d0b17824bc2d5ed658d85cc28fc72828258c85ce82e4151eb738d05cc7ffc3e020897054b87e5c18aebb390bf1b2f453872a1715e1c87f9b6e730cb7739c832bd4e71e7398bf1a48e34e73f939065b85a3c185ebb39b868829a42c5e16af0f0b828bdea720a8f50acab965ca721eaf0bd98f3957a72d65904976f4e67dc2ed3904f8ba463da73d8a90fb2b14e5dde2e028fa9cc2755ca7209cf06b6ba263ca73b4d90696a4b638a731f650b32a86a3f2731fff06068785d62720a81045b85edc11ee170d751c6c4e62d1e1fff471c8213c113e0c9f0fcf8797d25b2170d0586834b42d3ed65904cf638e6e1a20a690b8682a3d4c720a2f496c698e61a5a0a2f0f5785ecc2c5e16af50a4878bbd4731681063b827dc3beece590bd9834b52e9192398517b2f44195e1e2f055bbf0e73872f6d8de1cc2db43ec2ea98ce1cc27c4160a172f045782a3d287270d0da1cc7eb5d102ea98ca1cc785c2d5ee61106c982e4c185e1e2f0b178235ccdd2df190696859b43f5af2d978ec834bc165e097d578c831ac14d6166b1af287f3c3f6608730639831843ee60c8b046585cac2fd6171b068587a2c2be61f0b048db8f8447a2c1d9160e85f3d5bb20bcf16f282a64104a4da314008f95c2f0a0d450ba28773d7ea21f52d6ecc364d53b20c9917608594c2b8609136cec9928c12621eed040485b343f19d9d98f228890414e241cad4ece2764164a86d8c4ecec76418c9f1d9920bbcb6363b30d93325182f142ca615c32de37076618d6166b0f3587ecc18e60a730bc585fac12360b8b42807db66122e0ab70b57832bc145e70d10b17a2b630db3088906c983194148a16450fc48594c183aba90c56cfef857e31f2d98582ae36365b316af0b17b516325b3c2d904eaa8b6742b270d0e16cc785c196e168f6a6c85abc156e162f065787ffc3d5ed4590f976d3662c5ebf18ea6cc7ffc1a7e175f0b9f824fc3cee08bf772c6e3662fc61eb365e89c34542b216af0b17b7c643f5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf850b578569586f1df858597834bd5712a158d7c2e5e1581f208bf0447835b5c77217fecbc2c20e418720a390bd287e943e4a16a50ad2878bc1ada166d0fd68235c115e16af0f578773c179e66e90bfb82cbc1a5e0a6926d18a005750afc853ddd8803411b616db0f4d87e6c14760d0748c28905c14d639e560ec821cc2f9e0d0b0f25835143dca) (ReplayFast.packedGroup 1 0x151e0cb70417a92141a5a168f048b82adc2e5e162f065782abc3ffe1f2f05178785c185e8c8557c282755c90a086d0f3685fdc115e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| neg 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b1 : f 1 = true) (b2 : f 2 = true) (b8 : f 8 = false) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 5, 16, 40, 65, 79, 90, 99, 110, 113, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 1 ||| neg 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 5 ||| 2 ^ 16 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 220).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h5, h16, h40, h65, h79, h90, h99, h110, h113, h168, h193, h206, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b1 b2 b8 b20 b32 b39 b45 b49 b55 b56 b84 b96 b103 b110


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
