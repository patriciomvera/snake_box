import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,true,true),(53,true,false),(7,true,true),(45,true,true),(31,true,true),(55,true,true),(7,false,false),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,true,false),(53,true,false),(7,true,true),(45,true,true),(31,true,true),(55,true,true),(7,false,false),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 117108525703317)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 118208171548823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401))) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 48932092846103)))) (.fork (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 48932092846101))) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 14698127515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824421) (leaf 128104447402149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128104984289417) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61027123585039))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 33538661720085) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))))) (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 34638307581975)) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039))) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 98531217821735768226848834) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 1646665) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128106595147913)))) (.fork (.fork (leaf 114912455598217) (.fork (leaf 128106595131529) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 100344827885064449117683724))) (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708))) (.fork (leaf 131406606508239) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 1744981)) (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253))) (.fork (leaf 121510599237781) (.fork (leaf 134705007206597) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 135804116164807)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051105) (.fork (leaf 53332555800657) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789603) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676557187077582258228) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 135805189939383) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)) (.fork (leaf 136905775554745) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4424101) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4522421) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))) (.fork (leaf 4424157) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4473317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506085) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4456943) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543863340))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 13825564750)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 14698266670) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 1925235) (leaf 16644923512)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 1275125763))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 9866141827))) (.fork (leaf 10939949187) (.fork (leaf 13087563907) (leaf 11545476112387)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108312969388163) (.fork (leaf 109411541508227) (leaf 79791760605869319544422404))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 23641312026627)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 113810124955783)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 28039358603267) (leaf 83418980732527781374738436))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 100615985488007)))) (.fork (.fork (leaf 88520954929289) (.fork (leaf 101715094446217) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 6107389979) (.fork (leaf 12550643867) (leaf 10403078283)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126945623585573977877397636))) (.fork (leaf 56628003282983) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565))) (.fork (leaf 31338833158153) (.fork (leaf 57728185999369) (leaf 92919941079177))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)) (.fork (leaf 33538124849165) (.fork (leaf 1433647) (leaf 25841409253391)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 97318524477583))) (.fork (leaf 131403384938639) (.fork (leaf 130572843752768134553338000) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 64325524299813) (leaf 93091568025196665124454420)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 135801968418967) (.fork (leaf 35737953558569) (leaf 94300641405253634983526424))) (.fork (leaf 106115288719513) (.fork (leaf 67623924949019) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 124808194449539) (leaf 55530236715013)))) (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 112713432342661))) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 114912455614661) (leaf 51132458639373))) (.fork (leaf 121510062301325) (.fork (leaf 139035177109789777520525452) (leaf 122609573945543)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 1712209) (leaf 134705007206549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028628)) (.fork (leaf 66526963769429) (.fork (leaf 103972048106303450790821912) (leaf 119311441764505)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 64328209031237) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 127008828350631)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 139104664461525) (leaf 66528440279095))) (.fork (leaf 69826975162423) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 136905775554793))) (.fork (leaf 141303956283625) (.fork (leaf 8523833435) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 69827243728959) (leaf 141304358985951))) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 4227337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4358441) (.fork (leaf 4243755) (leaf 4358443)))) (.fork (.fork (leaf 4358445) (.fork (leaf 4227385) (leaf 4276537))) (.fork (leaf 4211007) (.fork (leaf 4260169) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4342091) (.fork (leaf 4342093) (leaf 4227417))) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260217) (leaf 4325753))) (.fork (leaf 4424069) (.fork (leaf 4473221) (leaf 4456839)))))) (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4505993) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4473241) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4456863) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4489649) (.fork (leaf 4473267) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4555191) (leaf 4456897))) (.fork (leaf 4407751) (.fork (leaf 4489677) (leaf 4538837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4407775)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4506089)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4522491))) (.fork (leaf 4489727) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 13087637548))) (.fork (leaf 13087653934) (.fork (leaf 13690830907) (leaf 13825065019))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2ab00ab4395a0cac04ad822b002b43e5a0f2c072dc3658165a032d0e960696c0a58125a012c1e2de0e2c062d0d16828b008b61c2c0c2d0216820b000b70fe607e681f343798179b01e60ee6837301737c3398139a01cd0f660766c0d98359a0acd01660e66e0ccc04cd0466803307d360f4c074d0da605a6f01a60ea6835340a98329b04a600a6879341c980c9b869302934049a1c4c0c4d81130213400983f1bf07c603c686e341718071b0ec606c6816343318131b806307a341d1a068c1a8d82a300a343918191bc0918111a008d0f860786c0e18361a0b0d01860e86e0d0c050d04868043078360e0c060d0d060506f808307034181a040c080d800307fd41fea07f41bf5c17e807ea1df506fa02fac33e813ea01f41ef5e0ef406f50d7a82bd00bd61cf40cf5027a823d003d70fba07ba81dd436e816eb01ba0eba835d015d7f0cba04ba805d43ce81ceb033a0d3a829d404e838eb831d011d410ea00741fb583ed01ed43768176bc07683b6a0db502da0cdac1368036a1eb5075a035ae1ab40ab5015a872d032d604b408b5005a0f9af83cd01cd4366a0b340335874d034d40a6a09340135c3c681c6a06350d1a051ac0468386a0c340435e083400350fea83f501f561bd40bd501ea87750375702ea0cea8275403a83dab076a036a86b502b57e02d41cd5066a81350235600d41f5507aa81d506d5705aa01aa875541aa80aab0caa04aa80550795783950195434aa0a54025587150315408aa08540055c3f281f2a07950dca05cac07283b2a0d940595f0cca04ca806543d281d2b034a0d4a82a540528392b832501254112a00941f1583c501c543628162bc06283a2a0d15028a048ac02283c2a0e140615c3428142a02150e0a060ac0828102a00141fe5fe0fe407e50df282f900f961de40de502f286790279700f20f7283b940dc835cb0572017287390339781390239401ca1f640f6581d906d9416ca03641d65c1ac80aca196504b200b2c3cc81cca06641a65f053201328719418c808cb0432003287e941f480f4b86e902e94074a1da40da58169066941348034bc3d481d4a06a50d520552c0548394a0ca502520452e00a41f25079281c906c960b2403250e920692fc0a48124a01250f120712c0c48344a0a2501120e12e0c2404250412800907f160fc407c50de205e2f01e20ee2837140b88338b04e200e287b141d880d8b86b102b14058a1cc40cc581310231401883e8be0f4407450da282d100d161d440d4502a286510251700a20f22839140c88348b05220122871103117811102114008a1f840f8581e106e14170a03841d85c1b080b0a198504c200c2c3d081d0a06841a85fc1508050a1c8506420242c1108010a1f0507820382e1b040b0501828741034160504090500820f02f07020302868141408040b0e020602810141008000b87fe03fe40ff21bf80bf980fe077e41bf00bf3e19f809f900fc87be03be606f81af9057c80be073e7067c027c823e401f03ef307bc03bc86de02de780de075e41af205781979825e005e43cf20e780679c34f014f202790e3c063cc08f010f200781fb9f83ee01ee437720bb803b9876e036e40b7219b809b9c03703d720eb9035c0d5cc157005721cb80cb9e04b808b9005c87ce03ce607381b39059c80ce074e7069c029c824e402703c73071c031c868e028e7c047038720c39021c041cc00703fb20fd903ec0dece0bd803d90eec83760176619d809d900ec0f6cf076c036c86b6415b005b30e6c066c813602367006c0fac83d640eb036b305ac01ac875603567fc0ab032b2095900ac0f2cc1cb00cb21a59052c012ce1c580c59022c8216001661f980f9903cc0dccf05cc01cc876641b300b330ccc04cc806643d301d3381a606a64153202981c9983260126411300133e1f180f19038c86c602c6603181d19068c814602467008c0f0c838640c303433050c010c87060306781060206400321fe80fe981fa06fa417d203e81de9c1bd00bd219e904f400f4c3dd01dd206e81ae9f82ba00ba439d20ce804e9823a003a43ed20f680769c36d016d203690eb406b4c0ad032d209680169e1e680e690334869a029a602681c690634811a021a700340fd483ea40f50375305d401d4876a036a7c0b50335209a900d40f54c1d500d521aa905540154e1ca80ca90254822a002a61f280f2903940d94f05940194874a41a500a5304940094878a41c500c53868a028a404521c280c29810a020a400503f93f83f201f2437920bc803c98772037240b9219c809c9c03903d920ec903640d64c159005921cc80cc9e04c808c9006487d203d2607481b4905a480d20752706a402a486524129002930f240724819206927c149004921c4906240224c109000921f8907c403c4e1b880b8901c48762036260588198904c400c4f0f44074481a243510151301440e448322409101113802207c241e1207081b0982c200c243a101a13f02840484804243c101c1303040d048282404103813830201024101200081ff183fc01fc437e017e3c07e03be20df102f80cf8c13e003e21ef107780378e1af00af10178873c033c604f008f100780fb8f83dc01dc436e20b700371875c035c40ae219700971c02e03ce20e7103380d38c14e004e21c700c71e04700871003887ec03ec607b01bb105d801d8e1db00db102d8866c026c601b01eb107580358ff0d58055880ac43960196302580458802c43e601e6381cc06cc4166203301d31834c014c412600263c3c601c6206310d180518c046038620c3102180418e00301fd107e881f406f460bd003d10ee806e8f81740674413a201d01ed183b401b4435a20ad002d1c39a019a204d104680068c3ea01ea207501b51e0b5003510ea88354015461950095100a887940394703280d288294404a038a306280228821400147e1f900f9103c886e402e4603901d9106c881640664704c800c887a441d200d230d48054880a407247832401244112200901f1183c401c4436220b100311c3a201a22051104880088c3c201c2206101a11f0508010887044182008230408000887f841fc00fc386f802f8407c21de00de181780678413c003c3c3dc01dc206e10d700570c05c039c20ce102700470e00e01f6107b081d806d860b6003610eb006b0fe0560196104b08058079860e6006610d308298009870e3006308118410c000c30fd007d081e806e8782e800e843b420da005a186680268403421ea00ea1c0d4035420aa101500e50c1940094208a000a1f0f90079081c843640164301900e90834840a4012438048078841c4206201a2182880088438401843c0840104200210fe007e0c0f8037820bc101e00ee0e0dc005c10ce08270007061ec00ec103600d60fc158005821cc106600260c118001821f4107a003a0e1b400b4101a08750035060540194104a000a0f0f200720819043480148301200e208310408801083801007e041f0207801b8182e000e043b001b03e0580198104c0806007a060e8006810d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef305058222c181617d10fe8825045f930e6105c04df2615b61edb0f7985fcc11160bf3168487f425b93098906e985d2418a20b4b0ba58202c14160c2b06ed85ee41a662ac98f8a825e265933f090fe848b262e9617489e64c95041a0d2cc984c4838a4191124c984c48374c1c960adb18b085d227e9324d1124485a447c912749860083624108e0a47041d82cec3fb60e7b063d8b104148129499ac08cc2262930ba104dc4852616760c7a9f24c25a44c912e4986f687e747491264998248c9227493179d1524cbc243fb93249847a820c411161e8b0f798282c2e360e5b19c44c1265a1216f3060587bcc14161f9b054d823d4671316a305818aa0417fe2db10623828ec3e8e249098c4c37b4721121898506829027d130a1b068d87bcc1016171b052d8bbc265131749069985d2c14160dda9a44cc4841001248986b48f02463e1288996008226a6113094105c048226104a08449f84c282c3d152f0984c48374c1c960adb1b0885d2266130801053087d8417012d09840085d8418c20b809c84c26241ba616f305f987bcc2fe60a1b06a587b6c3f3a1fdd1104cb8442e913c09847a82f343e8e0a3b0623820042ec20c610f7082e04179e0c0b050582a6c4f620bff15408d6025be30b690bb4820a24be30b730bea4e7c62f3a29f186b9834ca63e327711970487c615e20a0d04764bbc6550216a29b78c39cc1a6526f18400837b4191208890f58835c417012cf1851d837ea69e308891278c5fcc109538f184008286c1a361ef3040585bcc2d162d1093b8c5d1c3e8e08c7041d828ec3e761fdb073d8331c188e09071d384c5c611161e8b0f798282c2e360e5b13704e9c65d6208af18088d1c43fa217511f584d1c63d160a0b072d85a8c16062a8116d882ffa5f6308890f5487f724f630d4316d84eec61312088b0f798392c7b631f9d0ba44b6c611ea0d1d05a6496c618020db904dc8326419b20a409f58cab8412fd2eb19d2885fa418020d89046a8bf44179e17850b8c87c6415f22ea104f7829041c2a0829063282084195235310f798222c3fa217511d70825fa6a63080104c485bcc1c960b2b05c085d2411621e9104188322c1516168b06f985fcc10160cab0425829ac2e8a0b090bea8309410892fd187328f74448c20d3904e587bcc1c9628509ee8c20041312171b044d82a6c3de617f305058222c13960d4b060587f4410620c3912c8834842e921e9105c0493461802086106b48e244115e3c510f798222c3fa208310ba885a4465c217470463820ec3e761fdb06638241c74a20dc1052082684185a097e9d28cf38411a92a518600830442fc20a409e28c392c2e36269105e78918450a30989147087f4410621691197085d1c118e083b0f9d839ec120e25911ac8c34a42e91259186c48235419520cd10414831bc1b0a2ea09b48cf0841a352691860087f8414220a410fed820ec2e8e08f51248c3674139938918600831e46022261105e787f8414220a410fed820ec1576174714888cb825a231fd1041887d4413220b809488c362412a21f29047a827325c23179d1b08c23741a65261184008262448c239810f7985bcc1c9616a3072d8282c50231e8b16f04c046100209890b8d8226c15361ef30bf98282c11160d4b06058b7863fa2083104c882e44774129e1850d8346c3de6080b0b8d8296c4dc324610b514eb86101a0c2c9570c5fd4185932e1847a82f3245c30c2904144f3862df20d35067c4d3863e320db89270c7bcc111608309470c7a2c14160e5b0b514fd86107a0dd304118308c76c316bd06998226c2fe61eda9eb0c262414d20e690ba4495862e92396192c08392a52c30ba9066e4c58614ba0d3290b0c5fcc151608309730c2f2c6cc317f31330c316c2d453a61845088c0254c325a1062d4c9861be6086a9130c7bcc3f553c619ea087eaa58c30e2b06f98322a48c3083d044188c8250c308d506dc87ae4170a17d897d0c37cc13d537a18f498e6824f430c2105c04ee862e921f5105c04ce867c42171a91d0c23542d2a08a896d0c246c12a625a18bf98236a73430be30b694a68666021f91042d8d3042ef12ea19d50823526d4308db1350c5fcc12353aa184ca82be255430d1b0fee4ca862de60b809150c2f4c558209d30f6982b8c19260db29450c2004107a0c59042c85af417022721854d8ec8614160c0a9590c24ec16ce2ac09190c3a0c2d793d218f4485ec4148135218651894863de61f9a9c90c5bc41c3a16889890c258419c20b809f10c7bcc14352e2186f9834aa6c431f3b0b9d4988615320c991510c21f4644316d905204888614d63c218b518202c14b534218fed838ec1076093b0fd382d9c7f832ac10f694bf06558209d29be0c5d34159927c1841e824ac2e3616bd0f7e837f418092dc18b8d87c6c4b831ef306f98286c183621c1866e87f727d830d61057082e026d830a5b0bea8202c14d52ac1846a82f4c15e60cf306d94b30649820c1a9a60c37cc1c5524c186f987c6a71830c99054c89d026183093b07134830618020c3d0f8c822644e830a411da0c21f45683173b0f9d8349a4683083b06134f5063de6171a96a0c37cc1955354184fd826e24a83083b04fd4e50612f216a30715837cc10b53e418f7987d6a5c830a3b05834d906104626418551830143f361ef304954890610760d069e20c20ec1cf52c418b448d10611e208289220c7dac3f3631810f914c1061002171b054d87bcc14161f6b060587a342eea0b8091c0c30f412860c43043e4d6062de625818f798e6063f3616a294c0c7e6c15453181841e87a342d1a0b750bfe85af24d031f5904dc4ea0610761fda9540c20f42e060c830b5e4f20613120c9d06e94d20613120dd30719824cc2e91308184c482afc1b3e17489780c30f42efa09989380c30f414861f83043e4cc06125a16a29180c34b417060a8c9680c390c1086087c9280c2cec2ff5390184008262414be0c3f0fbf8c8025c03080104c485d3c119e09cf1900c2e042e920bf31600c5fcc1a9534018400826242de60e4b05c082f7c2e91) (ReplayFast.packedGroup 6 0xaf105204f8562eb60d12970ac91641079361593508212a4c2b1fed06b287c243f16084b0f7985fcc2e360c5b17784e0562e120c890bd287dc2402b0cb10ba24ff961cf626b9041d82bd4108e09c7041387e9c72713de598928307a5bcb171307294d79613120dd30fd98258c1ac617d504d88db925dcb17a51d724db962d521f089372c5b9451713ae5840082624107a0ce90b7485fdc191e17490fca82dc4124930e58f798d00241cb08d506aa85d6418022b850f498f9e415720dc10520837c4154209a50f8282e1c62cb093b0b834859611aa1e9305aa827c413492665860082354187a0b8506dc826e411b21f591b544919611aa0c271bcc820ec15e63fd89fd2cb29417012fa58600830f4108e1fa70b698dc942dc609e31bcc821f4181a0dd904a68c6962dea0a4090d2c362411aa0e350baa82d54754b3dd904144aa9614e217c49952c39ec105122a59b928aaa449f12ca5842c85dc42e4924a5861e8341c160e083b051d8211c144e30389b92c30f42da61ed30b718278c5582379906b3821f414760c0d16624a4961b3a0a6c9892c7a4c424b0d551d124f8963f2a2e2585b882c926c4b0a410720826c2744b0c0106c4830f4538a1fa70433820ec14760e7b06138371c10523dc504ec87b6410fa0a4104f182bd410e20a6c9ee2cc31449f20c7105f182bd414d929c5861e85b4c3da616e304f18ab046f320d67043e828ec181a09d91662c2a9c1a0534c5851d82cec1b0e08871fa24c3163e0e09871fa2c311415492f458600828443fc20a409da2c5a8c54c20a5299a2cf5641299234586c48b7c411a92d45952885cec408a21449ca2c2f4c1cce17671d2c4851611aa3645061e4b9161b2208309b22c7f6c2e763b791a10820ec3e760cf30f8987e9c1a4e3c989c22ca9442e7625691022c7cec1a4e270097c2c206418320c9493c2c2e94122a17d495c2c27ec2ff639b9041d82cec13c6096705338bf02530b0c3d0fed838ec2e76083b049d87cec3f4e0b6706938ab04740a1ed31dbc8274c3e262c989442cd9e42e7625690f9d8349c74093705861e82f4c540a3a051882820ec12ce2ac106d98224c7db22d99124c4c416187a09fb0fd3836e42da6089911ac4e8165a020c3c9502c2f4c184e0e27041d824ec3f4e0b671560880141b653005858a85f52400b089305694ffe64d023b6897fcc7e441af137f98fca85f524ff31fbb053d820ec3e76096707338bf025bf333090fe84d7e6108e1fa70bb3825345582176d0f694fbe61c8e1f3b0ffd4dbe65f42085a937ccf50455013af984c48374c1bca0be50bea4f3e61076089304b3836ca49f30c3d06138329c10fa0c0d06814fde6162a174497bcc37c42dd9377986f985aaa4ef332a906e34ede617a61fdb071d820ec12761fa705b3895e61b662ac11bec4a5e63d263ed898bcc7a4c7db23e79846a82e147b71367986008204417c20a40953cc219c14760a86913ccab0415a53c79868485e9418120e5906504e1e66d723fb90484834243d813fb98bea832542d620cc493dcc20041a720a39071088ee62dc20b809edcc5d6413712db9840087e542f4a27389cdcc30f413f63ed9041d82a4c75512eb98481821f26d73085106bc49ae6187a0e7b06bd85dec1076093b0f9d87e9c1c4e1767126c4a2e6100208d506d285d94169e1f95139cc2dc43e4a17a90690825624673083d0b5e85e0c2e361ef30b4d4e4e6129a08d504ee8278c13a616d30579835b42eba2238951ccf0e4187932398479836ca447309e30fd64f0e613f61ffb041d87cec184e0e47181cc21f415ea094c9fecc5b8c3f4e09d29becc5b8c13a527d986138de6410760af30fd387b4a7bb30bd3073d85dec10761f3b0fd385d9c43b32a9904694fb6613f630990bfd4db66187a0bd30bd18c1a41cde16d30fac8299c4a0209b8926cc21f455823498946ccaa0448c2082e906cc236415260c0d1bacc26e43eda09fb15acc20ec178d33598fcd8328a46b30a93043e4f566181a087c96acca1a4148d3559861e82f4c108e0a47041d82cec184e09670533821f474b30db3156087c4c3da52259861e821f473d2329906134916615061f030b5e4a16648c227211984481666c3209fa9fccc862412992f9997108252a6f330bd306138389c1076093b0fd382d9c6d312d99860087b4c68420a67059d85fec1b7209b90f8c8c8826d332ac106d98224c3da52a998b71836ca6533083b0fac8d502793309d3164cc278c10f93499854987b4a49332b19043e4e2663eaa0db2944cc39f42d793099841d82cec12ce0a671fe04dc6612ba0c72938cc28642d793b199b5087f725633089906dc4cc6617d60e5c918cc216c1be617eb072e4d4661ba6089b0bf98352c3db6316118404f8663f362e198f79893226c33083b04c34986610e208a89d0cc3074177d2a198611829541409221986c485efc2f3e08289a0cc374c3f361ef3140cc217415b60d32900ccf5843fb93fe98511834cc173627e986f985b6a77d30c5d17844afa617aa3d611af482a8a7bd309f10b524b7a63de61f8a9af4c94841c9525e99f1087f7273d30c3d1060821f41b72254106134bba61ba61fcb049582b6c17720d3306118301279d30dd30ba6833ac2dd61ef3040587e6c13b63f6986518bda618460d329bb4c5d343de60cea9db4c36e4137208d9106048da618761f6d051d85f1a6ad309e30469495a63fb60e3b0b9d820ec12761f3b0fd382d9c1a4e0c3d05e98d08455820a9304498274c48d3087d1c34c2b8c1b652869859d8299a60d30c01061e82f4c2f461fa3055785b4c3f4e0a67041d82cec3fb617fb1a70829027353083b049d827ec1c760e2706dc8daa614821699043e4eaa6184e087c9554c20ec3f4d32a9851d8219a455308d505c285e14185d34a9868d892a610160a5b06514a2a613120dd3042e8317465112f29851d8381a6e531ed5066a87c92765308d50fed830ec10760a3b050382c1c15f21fd50b824a4a613fa1f729894c23542eb20d5504dc8f3241a0926298400820f43e060a830b5e85c6c1536)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83b059d87f6c2ff625b09adecdaf4131125bd8b8d8226c3de617f3050d8cd643db6371c9b5ec2aa42d522e950fe84aaf6717a16a3115ec7e6c14b61ef3040583174563938bd86e985f4c683216a2905ec2624107a0dd3062d8296c7c3217f3040585ecc11b60d1b062987f742e260da904118300c1c093e3d90ca85b6a5c7b36911b8e4d8f63f360a5b1d1ec7bcc10160d1b1724488f6100209890f48828a4170209210b844a0f613120dd306b9836a419b92fdd8400826247a3a2e9d050d8386c12360d1b0f79837cc2fe6080b072582c2c1096168b0ba4820c43fa20aa9062885d042e1122dd8400826241ba6355d0be9829742d46085b062d8f8641be617f30f548362c109608eb0b8487a34158209b09aaec2004131216a30fcd8316c3de617f305c58bc24109608eb05c4838a42d1a17090f9087dc268bb30c105b3491763dc60de3192a4a17615b6330c982ec5ff42d19205d94f08c4327f3b0dd3056d8bba414aa0d329dcec32b43d192b9d84e38371c10760a3b04b38219c4b3b2ac11ccec7b4c13a609e31e0e486761b521fd09f4ec5d0417012e9d84c48374c3fba179d0fce8bc243de6088b0fcd87f44613a0aa29c4ec21f4513b1ee31bcc4c2761b520d731f8ecfb542e912f1d867e8bae26e3b0dd31cf887f72763b1f9d158ec346c5491331d856c821f2463b08f51fba4f4762d462d1d8400826243f360e5b0f798282c2de60e4b14084b8762d4608010fcd8b3b43de608e107308ca82783b0c3d123288d62683b08010b5187e6c18b60e5b0f7985fcc141616f3047587a2c3d1a168d0fe8820c411820b2105c0497b611c22fc89cf6c5a8c3f360a5b0f798202c1a36210c9b76c20f41ba616bd153a85c6c1ae625e89e76c5a8c59db080104c487e6c1cb61ef3050585bcc1c961e8b18364ddb610f21f7893b6c5b0c13ea09e3057e4cdb62fae0be306364f5b651c22d6d9ae685a8a6adb0801041e87e6c18b61ef30bf985bcc2e360bcb04758fa3412722b4d0b5e8296414060b8106ba88c0270db16a31b7c82b3260db083110d687f427f5b246117d6c5c6c11360a9b0f7985fcc1416088b06a58302c6b5b080104c48a1645bf2083110d6cb9142f223ba09756c39ec1af6177b041d824ec3e761fa7071385d9c445934ad86688f7d2495b0c3d05e982ef4168617430fa18230c10ee0a5f061f87dfc665b1ebf1196cfd242e5a097e9696c5cfc51b2171b142c89382525b08311896c5c6c3de6088a9f16c5d2410e60ba90bea498b6107a0cdf18408a2242d79222d846a830f43dca2d549a16ccd6414ba38cc9c16c23543dca20349816c7c145c820d669fe6c30f44e02094d04e987b4c13c60e03043e48f36176234409ee6c33f418252dcd94c6829326b9b1f9b062d87bcc2fe616f31ca64873617a6096705738c8e26d9b0a51052049b36788223449d66c5dcc63192acd8bfa85cb4149922cd84c4831ac3fd631f49a66c2ca41cb924cd91108ebe2719b0dd31fa6834ca619b17f306a585d227e9b098906e982dcc2faa0b29198c4ad363f360c5b0f7985fcc2de60bcb04758a932729b0bcb069c8d6d41271214d841e8f58457d20e4b0ffe8e3d2749b253506994a9364f7209390400820f41c320b7d1d3082e02709b0dd31426c5f4c4f19304d93808389c426a093b06bd88d124f1b098906e9821cc2d460a5b1f0c8202c14d60d1b149a85f52531b234104234c63652c2098890c6cf8642d453e8d9eca820025d1b098906e987f74491a084904198ebe41cba086b06f985faa491b098906e98e6043de60adb198685f4c10e624c90b5182ea46d81330d84c48374c1a662f0906b985dcc165236c105514c4364b02210d856d8374c3fba280d1a06834ca741b0801041e826d41b6a088d1b30823aa681b17b31330896841aa5280d86e9835cc12e60aa315308254a6feb0b8306c182efa77eb0da90ba44afd611aa0baf06c2834ba7beb098906e98cd64144617d305b98c7d65e2a0e5c90fac39743de60bea977ac349c6c420a40937ac7f742f3a1f9d178487bcc13962441049c82164608138f58f798272c127130f58f7985bcc66113f758b9682d325eeb0c0116a2880d44e020c270693820ec3e761fbb0b9d8f4824aeb21b50ba44e5d618aa0a2294bac2004170216f304f987bcc1be61f8b0bc58dad254eb083d1db08374a44eb08891b0a87f7258eb0801041e87e6c18b60e5b0f7985fcc141616f3042582f2c3d160d39049c823a4796a3ab51adac200410621fd10fa08ce52636b098910dac34a410613eb584b38219c44f136b58584828943ee13ab584008262414620e3105844f2d6100209890688820c2496b0c5104184e2d62d46085b052d8396c1be6080b050582c2c14d61e8b0bea820c43e2a089506284d4d610e617d4929ac7bcc15b53935842e834ca526b0ba90fee4c4d63f2a0b24909ac30041b120c2707138349c1076093b0f9d87eec1af6173b0f4485a2419e20af110ea820a2406b0c0106c4830f4428a29550f4485a242f620bb10520823c441a935d58b49821f24bab1e890b4482bc44daa21d586d8829027dab0e4b12e08252a6dab0de3043e49b5618020d89067882bc410520a41073d85dec4d72083b0f9d87bd46bf120d58414839ec1af6177b041d824ec3e761fa7071385d9c5aab2ac104e98278c2dc6325494aac30f43f760a7b13fc820ec3e7609e30b718309c64ab3945043e489561002088b0fcd8b9143fa20cd10fa88b6541945205584008b9143fa20b8104688ee5614460ca295cac7e6451293395869082e02472b1ef30b794f65616c223b896cac288c17020b9b06f9827ca532b1ef318cac206c19b9219586f98306c19b92e9584008286c1a361ef3040587d2c2d1617a90be882884611124958bd487bcc3e95289597c282e02612b17d5113085bca7e2b216504144bc56165217d49b8ac7f741bda3b15918c85a8a562b1fed1d8c8394a462b1fb906824f4562e420b80968ac7dc4161135158bc8820c24a2b1fa105204e4563de60e4a948ac20ec61893115950289c02422b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc810540834441cae27d29475c20041312240b1e408f5ac1d0209810518838c42e123c7d170a4f5ae50d636aa96b5c30047db20ab906e0829042d4209a504c38361c6cd7083b051d87e9c1ace3fc09935c7e9c10ce083b051d8201c1c0e376c9c35c308c2da1286b840082624107a09b506da82af4153e0b010440832343ed608eb0f7985fcc1516091b0fe8820c43fba0da906948d0026d573c4b1b65888ac14360e1b048d8346c3de60df30bf98202c2de60b6b0b8d8362c109608eb0b4587f441062362b169585fdc5c292d2b8400826242e922a330554889d42e120c650ba0826c26c57080104c48212451961f01111e488ae100209890fee880ac109228cb0f808c74a60570e5b0651480ae13120dd311e585fdc12920a33170a886543e3523cb84c485d241b521fd104458322c15161ef306f985fcc1716254a9b65c392c12961ef306f98222c14361f9b060d87f443fba283d06514a32e13120b891ca587f741a52083104458322c15161ef306f985fcc17160e4b12a5c2dac5ce5394b84c48286c12360d1b0f7985fcc10160b8b042585a2c10620a291c0a4f12e10020989041e8e82c11d20ce9057485fdc1a021f011b858286c1c36091b068d87bcc1be617f3040582e2c1c960b6b0585838ac109608eb0b4587f4410623c8b05c482ac470293c8b84c485d241b520aa9113a82fd43daa0c8d073a825e418a1370b84c48374c3fba1f9d172487bcc11161fd106d485d2412963ed506f9835cc2ee61f0b0695830142da13a0b84c48374c63a6094905198b7045c29340b90ce87f724817083d06e9822f4197a0e330499831dc3fa60c3304568bbca57e708d5061e85b4c72061ee306f1832d46f32087d056c82ae243e70ca306688288a5de72773050d8386c12360d1b0f79837cc2fe6080b0b798366c2fd6084b0b458296c3fa20831111e8daca4ee709890fee8fecc3de60b8b072582dac54e60d2904188322c15160df30bf98b9ce1b160d6b0425823ac7a652a7384c48d2041b521fd1064582a2c1be617f306c58212c11d62a329fd9c262411161fd10418836a41a523ed51a4048ece1c96094b06a587bcc1be617f3044582fac3f360b9b05f98dace40aa0e5c9359c5f5475670873072e4aace11aa16e514c248ace5c2a171b0f8d8226c61fa1ef306f985fcc13161f8b04b587dac2f16176b06a587b6c7fa63d3384008262454660b89062e838a4599217090bd287dc414021f210fba832325467080104c485d243d5208890b848319413620a01056082fd419193fd384c48374c3f3a220893e9ca4b45c293bd38f818c74a57a71f5119e9cb914170123d386e98aa042e3630fd1a8c8e74e3de60d7319ac4c74e1002098906e9898a45c2a171b0f8d8226c15361ef306f985fcc1416088b05f58286c3f360b9b06a58302c1062215305c4836a43ea20cd10fee82e0413da2e45072e8328c2fa60a2290a9cd64413113e5387418220c170609bf0f4b8243c116e262c9129c30f417a617bd0fde87a8c2f461fa304318318c12ae0a7704bb85e3c1abe093f067f8aa8c6bc60b2d04c2835a4732709891449836fc5c2a171b044d82a6c3de617f305058222c3f160d4b060585fb461fa3a1313144a24e131232130fe78bd143fb6083b0fd385b4c3ffe1fed15408c3f42e36089b054d87bcc2fe60a0b044587e2c1a960c0b0fe88e84e1062223d1dfa4c84e1b0624610fff85c6c11360a9b0b6987bcc2fe60a0b05338222c1a960c0b059d8291c6b5a0c7f05bf8b78e2e5a35c29af1c35a4165a366304c28a58c65c60d65073287ffc3f9e16d312a18bd1265c70d891cb18bd1414221fdb1e8e820ec155e09bb06438271c3f4e21630b6987ffc3fda2abd063f823d43f5a0c6d0b94839c272c73d6d0fe74a58e1b7e17ed1a0e4858e11aa0a950b8c837126cc70985143185c3454a235030fed820ec3f4e16d30fff825947ad9286386df88e8c3f9e36790fed820ec3f4e16d30fff82fb4683923a3846a8f5b412ca08650fff82fbc2da60867051d82a1c7a3a0aaf054a87ec417892aa3846a820f41b4a1f351ce187ffc165a3123047282b9417de1fcf07428360c51c22d6d1eb0885341c960d4b0f7985fcc1396089b138c834e26247098904b487fb450462a810b8d8226c61fa1ef30bf987e2c1a96342384448b3243d5217489411cdf0c3f9e27c306df82614683937c38742881724f8708d517a282d9418760a3b0bdd85f1c768535c38bfa8970e11ea0c4c9ce1c23543dca1765046985b94113e1fa70fe7825a410760e8505dd82f1c165a29e11ba18ed0c1b7e17ed137a8ba346ada16a29ba1c2e0c1b7e3b4385bf830042fea1f6d057685b742d420bf092a1cea043f4d39438f498291252870bd304d98315c14ae27829721c5cb42fea0d4c9321c30f4184e096715608c80c14ce0b3b052382d341a9a0cf51eac4c10e2e5a177e9021c2f4c3d6609b3062b89e0e3f6e24ad0fdf4ae0e56062f4499c1c300411aa0c3d17418e40c55820af304b38de64107609fb1c7e4ba0e18020c3d0fd38f3f414cd2a83846a830f4156a08b511a2839ec1af6083b049d827ec3f4e0e2706dc826e43da62f1d04e94ac0e1c762b2114fe48c0e558222029e81c5afc1c220dce9a81c7f3c1c220dbe9c81c274c513a32029881c30f417a60b430ba187d0c118609b3199687efa64072afd061e4880e17a61ed304e98224c3dc60db29c01c20ec12ce2ac09801c84d44ad239fd0fdd829ec4ff2083b0f9d8259c1cce2ac10f698224c152624689cfec9754180129fd861e87f6c2e76083b0f9d87e9c1a4e245d04e94abf63da609d305498db5279fb083b059d8309c2ff638fd86dc89884137130fd8b8d8226c3de617f3050d8352c40313b7d841e87bf45251337d841e825f412f13d7d9aac88c725afb1f9f118e85e7a4afb17b105d889d2252fb171505c8839e242fb080104c4820f41d0209810518838c42d7a1f091e3ecb7a42e352c7d85c8820c4151617f304258b32260fb0807068388c527f7b097b0bbd828ec3e7616e70bb38c8e2677b) (ReplayFast.packedGroup 6 0xb950fca826a418aa0b4f1d9b8253c3d261e8b1d128282c2f86302a9da7c2004131217d50fd5829ac3de6080b0b7985a2c766e0831055487d445f8e0b809b27c20041ba60cd504398fe3c15b61edb1be487bcc2fe61f5104458cc6417e633d29fc7c2004131208d506e9834cc681e0aa90fa883344129e3f0f04188bf1c170216f304f987bcc1be61f9b0f6585aac2fb63b7d065188ce412b217c30739831f46e523c1d109282d3a7e1f080104458322c1516168b0f79837cc2fe6080b0b7987f2c16560e0b0715832ac1b5617eb06ad8212c14d60b810bdc8397416120cc106c88cfea681f0801041e8ecdc11160c8b0f79837cc2de61f4b067582f6c13d617eb0bd48edf41cba0d71119c82e041cfa174d06c882b327def09890441891842e361f1b044d82a6c3de60df30bf98282c11160b9b06a58302c46ee17489fbbc31345eef08470523820ec1676096705338967246ef0b2d06e98d6b4766e257799ac83344144617d304568cc627cef0d69124b8360c1d06088305c18dfd4137e1e9706cf8337c3d7e0d0f055f82e7c121e08b7123085c6c3e36089b064d82a6c3de60df30bf98202c1416088b04c587e2c139608ab04d587eac17d61f9b04ad85e2c11961ecb0b5582e6c2eb617db06a587b6c3e560c0b119b4bcde11aa0e3518168ab02766f0b2d0fe84acde187220890ba248cde100208d507328ff5c19ca176506778387c586e3e53065883454161217d50bb88dad417020c19061c4b0de16e21f95058485f54128a16b11450824927faf098906e9895a473ae3e5311ab89bc4135217d50596821cc6b5a0e5c9cebc26241712098905948bb5a7daf0b19061c4bb5e2faa0c0104c48374c3f3a0d9d07148297416120d330bb18ae7410aa1f71042282084118a0a41067782f0413820be3053648d5e13123e531378885147cae29970b54822242fba35969f2bc300413120dd30fae82ea43d5208dd0bea82c241a660d13058a833bc3f0a09b105f18c4d41c820e1f052087a4c2d4209a111cbc5b4c2dda2d9795ac87e9a6b2f299712cbc395418aa3b9494cbc20041ba617d50bd4821cc1ae20b71069982e0416262f850fb9830e47ec20b58924bc2354107a0dd3059689bac137e1e9706cf8337c3d7e0d0f055f82e7c121e08b705678c4ec1bda1fed05df8aacc2dca2b9d12328ae147df62aa70fe88df2411160c8b054585a2c3d161ef306f985fcc10160a0b0b798392c3e961fcb0495833ac1b360bdb04f585fac10960a6b072d8c20474ce2a6717b38e39c2faa087306998397476fa23390ba6839f4159938e78fca831541c3e0baf0f498aa1a5ecf0989046a820f45e120ba9046e85f543e2a0b150651834bc17720cef0f7e85e142e320a23055c82e6410093a679e338a99e15aa0c091133c37742f513c678400826241ba637a7058485aa41ae217d505c083644756537a78400830043e621ff10ba082e0410420a4105e0836741bba0a6d0bd48278c3f2a0c551e0e8387c550e0bae9553c2004131208d506e98b21c2d223b871ae38c2041b520aa90fa88334413520baf05c28bf1c170216f304f982fcc3de60df30bf98262c3f161fab0fcd8232c3d9616ab0bed87b6c161217d504d882c541a660ca31dbe839cc2f862db910728387a5f8f080106e985d041b220b09042585fcc18d6353511664d71e10020c01046a830f41c960d4b0ba587bcc2fe60a0b0fc5822ac3f561f9b05f98376c5a8e1f310ba082e04104208d1052082ebc17820dc105c282ae411b2087d04f18a4925a8f0801060082354107a0c3d05848248417020e4104c8836443e820a41069787a842f0a0ab90b8c8226419de087d0b7e88ce414fa0ca3056282c5471993b878400823542f4a0e1f0f498aa1c175e0cd104688c2041a9617f305f982e0413220d2f0bc289cea550f08d505c285d641aaa2d6a9643c200418020989046a820c411160c8b054585a2c3de60df30bf98202c2de60e4b0fe582cac1c160e2b0655836ac2fd60d5b0425829ac61020aa90fa88334413520b8105d785ee41c820b85052087a84157217e919fd87b5418ca0e79067785c641a5d33fb84008374c161217d50b5882b0410e61f8504718e1e41cb93efb84c482e24185231b504458322c1516168b0f79837cc2fe6080b0b798242c171616cb05b582d6c17b60e0b07158212c14d6373b19dd837741312083d061e838a4165224c917dd82b542f4a3b7d070f88ce416261e93063e825f43ee621a5043e85de418460ad915fa8b5aa5f770801058485f54124208550fb84ceee131208d506ee838a4165224c91d5d85f54172a0a55042a82ebc1c3e0b8513ad4eaee1002083d056a85e9476fa233906fa82c4c12fa0e7d0fb987b0418463c7905c04dcee1a520988939dc235418ca17a506778387c152a17190f498afcc1572175919354c4ee131208d5041e8ad6c2dfa17030f7e82efc2dca32db05c48300413120c3d06ce834a41c520c5d1b65820c4117e298515ce8919457d60a8b043e87bcc2fe609f504f182e2c10960a6d166485c24138217a50520820843ee132db966d88b6e3d160a0b18154b36e3fa20831186d8286c472a3a5a986dc26243fba0da918408d4841c95275b8bac87a4c5ad52b5b84c48374c5f36363d18c48c16c70b61fd104188e96c3fba0da918408fb544cb70d7306514e96e10020989050d8246c3de617f307258212c43d5385b84458e8f42d15305b84c482e24776231b497cdc262411aa083d061e8374c6d962beb0f7985bcc2e362a810b5e82efc18fa16e5155989194783a087d1f8d82e24636a168b0f458202c14160d1b072d87f7419460d7312644fc6e10023081148d87f7412360d1b0bf98202c1096168b0fe8820c46b7a2eea948dc300413121f5d06d48bc243d521fd105d9832fc19160a8b1ca2824341be617f30f9d8362c10961fc70b84822242dda0c650b508d89257d7098904458286c3fa208310fee836a41a52308094f5c27ec700609d290f5cc2047dd70aa91775c7d447d3a17089375c200413120a830f8185fb451d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87d0f618363415b20d03060b85f0c9a816c6186008362417a62f4506a782f8c2da61fa7041d839ec130e09670414836cc42ca095d0f50829b4ef430a71052055e862d9e0d9717a251e8619863718bdd0c2d3c122e2f44b5d0db884187a1e9330d087af4181a26b917bb8253411ea0aef0b678365c2d6e221905f182b6413e216d3155491702c3430c0106c482354187a0bd30b918277448ca2b9d17bb821f413c60af50b6982534169a1fa704338319c2fea083b051d824ec12ce0dbb0b938239c3d8e2ac106d987cb412ba0cc30639829b415fa1e95049885f041ce157218400820f4f84208612c90833a415d20a8f04c7834f43e7a0c4f0bbb837dc121e0a1d0f498fb647cf25201057b564861ba64141168487f7473a616f2b090c30f41b7a0bbd052b9d502dc430d1f050f96884123d5621861e8378c71394621857785bbcb4432f77118e5a88618020c3d0f74827a417ee29790f5c5f08613120dd3236087f741a520d73116d820c288430c01046a830f487821ee904f482fa4181e1e8f06c78213c3eee0a4f04fb82fdc17c60c1d0f499f7041a1e0d4339e0d0d04a3820d35055c50f0699827dc18bf682784ed816dc1847587a329b830d89073d833ec10d20828a2e0c362411aa0e7b04c3820a416aa09a4a8e0c27ec2ff6083b059d8259c14ce2ac106695db0613121f9d3560886d28d83080120a087c0472956ac1841e8222c2d161ef304058346c49920e3d059e89dca99830c0106c482f4ccc821fe5040a830543e2e093704cf82e7c11be1f4f0bb78207c1a864f41850e87a4c17c616d321a087e9c1932083b0fed8261c14820cd9055250d061b8a2a790b6957506157220590552535065a3a0ca2baa0c21dc6205554185e78373c199e0d4f041782f8c62294941841e8328c3dfa16a2b0a0c2fcc5a114141850d8346c3de6080b0b7985a2c5a1231b4b320c30041b1208d5061e9f6043d460d57073b834fc15fe0dff04df85ffc2f9e0def0f8f828741a861e9312b48fb645e8a25b1065a834d472061fa70433820ec14760e7b04c38309c150e082910b28336415b20b390520821f41bc62aa4bec0d1204eb023e1920408328aeb030989068491602cb0329950fcd5160642be24c8bcc0cf97c131159819f1e834cad303080104c4820f463fe1f690474833a415d217e7056b87fdc141e0a8f04c782e3c2f1e1f01069e87cf4b9021ee1061c8d97c17955c818bbb9c404be023e1906519020489032e19050d5e20613f60dfb041d828ec3e0e0a8705228858a81031fdd1f1e8ff7abe0308d50f7685fb43fda090f062785b941a86246514c28bddc5e8a69010600830f42f861f0f0bfa825342dea0af50520821f4783a16d911525a4065c325c00a480c5e1467057101846a829cc98021eed0bf687fb4121e0c4f0b728350c76f2246515c28bd144cca0af7052a94806184662018602824ac3de65c018b4d87e6c73fd4c0184c48374c4bfe2bff0fee834a42ee60d730bea87eac14d61ef3040585c2c1256168b060285b442fa12bff868d82c6c10160a0b052d839ac53fd25ff85948262273ff178305514a7fe45be0dd298ffc84fc75fe2e3e9f7fc7b8479be246113908d77a75ff0989041e8374c3d4609a306d182e8c1aae0e770fc782d7c1a7e0aff06ff838f4137e353f0bff83474597e1ee113df87bcc2de62e5f1aaf8322c3d160df30505832ac1cb616a3058182ca4131208d506bf85fd41c520c5d0462821fc1bde08f50b96833947eed27bf84008262411161f8b06658272c11561fab04188ecdc3d220b910514824a4118a0b090bea82c6412422975061c48afe1722171505bc4b2fe717e17ce9a5fc7bcc2de62d089c5fc2354427e09bf1a9f85ffc1a8616e5068e885145e8a2f7706bf88c7418ba087e9a9fc7fb470be0e53168488e543eb5213f8bf68278470bd2e3f95ef8b4242de60bf318c487bcc2fe61fab0f6d831746859243f86e9834cc2ec608550422823127fbf0dd30fee8297453e127df8ff68aa0462192bdf84c48c57c6bbd23df85f1823d4573a0c6c9aefcb97c6abe088b0b4587a2c3de6080b0505829ac1cb6098906e982ca474bd22df992f85f5279bf098906e98d6045cbe355f044585a2c3d161ef304058282c14d60e5b055182ca44be224c89eafc374c1ae60cdc9aafc26241062225f051482c2262bf16f310afc7bcc7cbf088b10da4b97e60be09889b2fc5fcc151621b49d2fc5f544992325f85b98328a44bf080104188ecdc3d22092105c04e17e13122cc9182fc34a442c2084a9fcfc399475692f9f968f85b5a6f3f080104c48d47c1436091b068d87bcc2fe6080b0b798392c2e36084b0b4585d2448c20b2d1d9b820c415521f5105c0836442e822d1f0f6785b3c2e5a0b090bd283194169e0d4f047a85fd43d260be306268b5642da52d1f92b48bd126a3f09891f7b8aebc2e920e4b04a585d2c3de60df305058342c11160a2b04d587eac17d61f9b0f8585aac1bb6301f85968ecdc106225691ef74dfbe2f4a0c6506b74efbe100208890644824847d393def97a2897ba5bdf1f3105844d7be759a0dd292f7c36741802083d061e8374c4f5e2465065185f0c3dfa2339063e825f410fa3c1d06068d1bc56de17d505b987fe451522dc90720829043d4222a495b7c200411aa0dd30439834cc1cba0e73061187e442da2094f064a824841a420e451b9482d3c1aaa29c504ec8a4543f4d346f8bd283194169e0d4f12d782f8c13e223970b6e87b3a4f5f0ded1b8e8cd62575f0ca906ce8f73c2f4a0c650596896be18020d8912b48bd14169e0d4f0f4982f8c573a16d30fd3820ec1cf608290638829b411ea0bc1057a85b3c14822ced0f50893e44e5f17c306514ecbe10020989041e87aa41b5208dd06ee8ecdc11160c8b054587a2c70b61ef306f985fcc141616cb0fe5824ac1b360d8b07158212c1cb617090651826c43dfa0a230500833042e820d59040285de417713dcf84c4895a45e8a0b2d136787aa41b520ddd1f67cecdc111224f1054549b3e13121fdd06f68d93c769e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b040585f2c1a722b95049c55d261002084b05e58322411120d39049c833047a29534984c487e2c14362fb0bea4c306417015d4984e987b4c11263869135c55526829217ceb2a4c8c741afd454984c482fcc2fe60d4b1ed85252618022621061e545261b521fdcb0a4c97b4100141498bf8992241b4a0d650bd2831942ffe1f1f06f79e624ac125248b524c5fccc2814a49850e8ac0c67055249a6c487a4ce8926c4923c4826fad8930d43050e8ae0ae89308d523c4826fc1a860a1d15819f1c467060cb50bc28c80c195e1fa7168e8cc041076087f132185cb41afd478997799ae24b71336910fee5ae2613121ea906d48ecdc151617f30425823ac773a1708a6c4c262497e23f1caac4c262447661748a2c4c7b7411e57989846a87bb42fda0d0904df8350c570a246514c282f8c3d262f450b69961c467061fa7043385a5418e21785041d828ec195e0a87168e85f1415460b39054c85f0c49f1648984c482354b7e23b450bff85b94ec121eed0bf6826fc1a862b8512328a6145e8a2665053792c244ac20cd114708ecda96132d090630820242de609f305f987bcc1be617f3044587eac3d960d2b0b558352c10563481189a8315419a20d590bea85f44100a0a7905dc5d826cc1256099ac08b422cc130989360485d241c960d4b0f7985fcc11161f8b05f99f02610623bef1d9b5b026131268090fee889d41a360aa9040585a2c766d680984c487aa41b523ecea804c286c12361ef30bf982dac11d64ff185fa85a32efe363f10fee55fc613120ba90b54889d2f7e33ec1040056fc613126bf185c492fc618526330b9f8c5f0c145953f18591838b2c7e33d5f055150fc63dae0d4305bb577c63eae0d43040b537c6a8e20d88baf8c23d418fd55f1846a8313c2dca1776bcf8c235413fe16e506e7527c62faa08551264547c63de20a0d11cb8253415ea3c1cb778c22643e322a20bb78c360c147156f192b4891945eee5af0bd78c5cb44b855af1860083624463a094d1ff282bd42dea08291e0e829042dba1ef111cb85b8c816144f1b3b882f4af1e30c3d05e985e8c3f4616d2b878c30f417a617a30fd182dfc2fea2396b7b8c30041b1209310b988cdb2cee308470523820ec1676096705338ab043da609d304498aa62fae32cc11eaf575c6103a3a18b6b8c5e2c3ee14d7184c48374ce2e21fdd188685dcc16522a811e3085f52e2e30dd3050d8246c1a361ef30bf98202c2e3608db052d8aa0412a60e730551569c61aca0e650417529c61be60c1b18c6549c613720ad9066c8daa2f8e327d9046a571c61cca0c6506a7531c63f4e33bd0533551c61cf609871f8a511c613c60af50636561c611aa0c3d0f4988694ef6216d30f698278c196a087d056c826e2ef630c0106c482354187a1fa70433820ec14760e7b0f838261c150e082904f8885942d4a0cd9056c831141482087d05f18ba0c14e21e99069a85f12c3630d89046a830f417a617a30fd18318c16ae097733288227af5630dd3069982b6c3db61ef30bf987e6c113626e0be58c3004187a0875063a828fc143e1e930fb682f1c6cd617c6b458c5b4c3f4e083b04b38ab04439940b1861e8278c783a087d06068e514129a1f3b0f5687f1c3ed95b31865883454118a0b09061285f52c6630dd334c08369415aa0d65073285e9418ca44210619829cc2fa64e310bf682784bc621f0305418daaafc63386b0651578c68d82355d0fee538c68ea24c312518908c43f9e1f4f041782874c8614a3185cf836fc177e0c1d3218508c61a861fff046f82074c8614c318b5f827fc1a860dceb218c2354afa20d0f056f87afc177e0e1f067782b3c3d263a05061382f8c10764dd1150255f4611aa55d105e78333c3eee0d4f05a7820bc4e021e9306139550410760be326e8c2bcc3f4e0ad2aae8c362411aa0c3d05e98350c18860943052787cfc17fe0b770fab8327c2fde087d06138289c1c4e0d27041d828ec12761f3b06438211c138e0d8706bd82d9c2e76082906d98bd1416aa09f10ff187a549ea209a5062e829fc11ea095d0fd6835b460860a4ca7a8c30042e720cd93bd085f128ea30c0106c482f4c8aa21fe5040a830543e2e093706078267c173e08df0fa785dbc9e82081ea2a8c362411aa0c3d05e9949442f461fa3063182acc16ae097706df87ffc113e0a1d3328c5b4c3f4e083b073d8261c10520b551ef4549461b120bd32b9087bb41a120c5d3fc882a743d3a16bf04ff87bbc163e17bf047a82f8c3d261fad13bc85b4aff230c3d05e994044149e1f3f05ff82ddc3eae0bbf04178327c2fde0a7f047a9a6443fc6081306d98259c16ce083b049d8211c1c760e2717a28cd12d323591117a292244bd22083b04239fa46463a177eaf48c30041b1208d5061e82f4c1cf6098706138259c10520db305aa827c43d2a09a5056c8336410fa0a41066182a6414e20afd0be28229c16760e86a448c2354187a0bd305c99744410760c2704b3821f41b660cc3054c87a5415fa17270f93828ec12760dfb0673896c4196a47a0ae88c3004108e09c704a6828341ada0a410538831b2b2230d89046a830f417a61fdb061d838ec2e76083b051d824ec3e7609c705938361c1af60b670693820a41b660b5504f88257414da641105c9821f419860a99057e59046187a16a504d287b1415b2087d066182bf2a02362e1061e9df84177a0a57043b8263c620577e186c482354187a0bd327709fd84117e0997065b8387c19de0acf05f187a4c48ca16d30fd38219c10760a3b073d8261c12ce08e704148ab041b6621650f4a82b648f42087ca770c300411aa0c3d0f74827a417d21f7704fb82fdc17c61e9339e058b8618020d89061e821d418ea16970f9b823bc143e0be30f4985b4c3f4e083b073d82f1c105209f105765fd8618020d8912b49ae84b6c209310b9885f5c47be16b6adb0dee843d2657a106008362411aa0c3d05e989194573a08f5363087c44152217e7040b8385c17c616d30fd38219c10760a3b06538259c3e8e08e71560836cc3d2a095d23d0831cc1b9a) (ReplayFast.packedGroup 6 0x17f30f6d829749ae20d32a57cc2624107a0dd3307c87dbc2d7a171b044d8c3f43de617f30fd58352c3db6174905d4823742faa08730699583e610025e792dbc8c3f43fba2a81050d82c0411021ef336048d002b6f3098906e9925e4e772174907258252c3de60df3044587eac3f3617ab1d9b85f542ee609550ffc8328a92f30989058a8bc243de64f593f3ccdb2c2e915e7984c48374c2ec20c612c3c85d246802094b0ba587bcc1be60a0b0fc587eac14361f5b0bc585d6c1bb61fdd3f6c85f542ee645b90699561e6ff720b152cdc8233c51b22a75046e8c3f2ff7373b90fee8286c1a360b1b0f798202c14160d9b052d839ac4b2e17d4b9dcc2624175208dd0bea87eac18d61ef30bf982d6c5e1208db22dcc5c4c1ac60e52acdcc262419aa0915058a99ae45e121ea90f7987e2c19961f09048c82514cdb166b9846a8c3f43fba2a81050d8246c3de617f30b658212c1ab22ee906d7835542eb23e7904fd820ec3e0e098718628311414260ca5158a825c4168a1f08af9cc20041312083d06e9823a419d20ae90b748379c2fce08d7064782e3c3e020d3d0f9e85ddc189e1ef704c182994121e1fed306c92f643fba0a1b070d82c6c3de60df305058392c12560adb05ed832ac1cd6174923ec83354162a0d33311c9e0e456296239846a8374c14260e73060282bdc1aaa17591f3c8950461897839846a87e4c3ee6081d061187c3c15ee17f506aa85d647cf209fb151c820ec172630c4a3ecc374c2faa1f45072a9076297b3098906e999b642e920e4b04a585d2c3de60df3050587e2c11561fab0fad85e2c1bb67ed90bea87d142ee641d986b1834cafdb30dd3058a834cc3ee209732b6cde3643e1166d984c48374c17521ea9046e963641a662f090b6d87bcc1be61f8b0fd587d6c2eb61f090bea85c4cf1b30b45072956366162a0d630bea87d145a82086ab06cc262417125c80bfacc2e4452fa2c61041853d661312088b050d8d02aceb309890b8d8226c3de617f3044587eac1a963b370bea826a42e915d599c2f99822dab3080104c4834441cae083118968aa02f2b3173f04c18337ad2b30989042e8317454ea6159846e85d2282b30b2d372c5f96669125748af2cc25a496316e5986b48ebe4d35230f50fd559966187634c5069d5e9661a0e1f04ad2cc8e0456822f44a52cc30f4c6320d9f06969f66417320cd9056c85d643d5e0c852dcc825a4963277690faf827ec2ff6083b059d8309c14ce087d063e905a43de61fab1d7c83194a7320b6eadccc3004187a09671cd482d9aa7332ac106f187a4c19a57d99846a830f417a609b904fd837ec17f6083b051d824ec3e0e098706138259c150e1f87244c835a4130a5299394c8ab04d5d20c930b49836cc10fa49a927745ca6696321f5ea94cc2dbc2fda09e106328ebe43f560c6b053587bcc2fe6080b0b798212c2d167c08a44cc235418d20a3504c285fb413c24b190faf9cc6416de0c4506328329475f209711a78831aa963346e93a745cc663d260be328e058c6611aa170d04b493064146a098505969dda413f617fb041d82cec3e0e098706138259c14ce54e9270c9b3a48dd24ce8a70cc2dbc188a0c6506528ebe412e21fab063587bcc2fe616f304258b42411121fed21f487d7a98330b2d3bb4827ec1bf60bfb0bfd820ec1476093b059d8261c184e0967054387e1c14ce09852a74957a416de0c651d7c87eac3de6171b21f487d7c550274e8a1f4cab041a3a22a104e98fb642dc65ca8aaf4c2354187a0bd3367491ba43ebe2ac12d349aba416a60c930b49836cc10fa4ee98f4a82a641b8a08a50b5a51ba61aca2a811e308ebe2d5d308d505e9947043dc60db30baa85ad42d8a0aa4b674dd3a499d34a490faf5d3a61aca24ccaa74c30f417320ad90bac821f43d5e0c7d20b487bcc3f561f9b1d7c835942d464f69a4a088ce2eed30db91f3c826e49cd217e90f578336415b20b6f06428830418ca3af90517821ac1be60e2b04bc555a618020c3d073d835ec1076093b04fd838ec1c4e527106dc505a6107a171b13e08d9042d794e69861e836e4137225b1054c82b6476815a69ad948bd144b624c7104fd8fb6410760c930b49926a498514c6985b9834cae8d30dd314269e1a2c8d30d6504a9511a61aca0d52bc34c374c621a398138b88e932e0d3342304c4541a6134a606986f88290280d30a3b061d5fea61be21ed904d25bea6130e0d87041d828ec3f4e6aa8a3d4ccaa411f57ba9a2789ebc2b75308d50f728e112975308cd072883732a75344f104a658ea6465a1fbea1d4c2c243e6208a8aed4c31c417896da98ff687d5a9b5316f504388253414da086d0b71839b4816169a987329ab2293530c3d05e98309c12ce087d0bf1836cabd530e7b06bd85dec1076093b0f9d87e9c1c4e176739545aaa6144e0d673954c9c04460552a98f61912a2c5531f5705f18385af9530c8705e2572a6187a0bd306138259c10fa0d9306d9512a617a62ac11b8c836cad1530ad30b698ab0468ba2700b054c281c1c0e083b051d8fad2de530801041e9eca411d20ce91730838e2f6534229399456ca62e762045158152ca6fae23180b994cf204aa520e651d7c87eac18d61ef30bf985bccae91552994f087f742d4609890fcd8396c3de60a0b072587a2ce5921748bf14de8a414da0c710538820a49be20a410f50947c2f4530c01061e82bd42dea087d052082c345ef1422984c48212418920e652814530a6184e096713808bf02c85308d5056985b4c15e63114b414c21ec14760dc6b814cff7c1545502986e98a7843fba0a5d142e9eac43de60d7314c055f26107a0dd3045e832f43d4609a306d182e8c1c66093306ab831dc1cee1f8f05af834fc15fe0dff071e82cf43fa60c332aa48a524bd9217f125f88958413115ec984c482e24cd920e65296455b261aba0a6cb364cda441bba371516768cc02d5932c750b5152b26479a2f74b964c36a4766d52c9840082624afe253490f7985bcc1b3657490bf982eac18d6091b062d85f543fba0aa30f548288c1112))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0b0b5582e6c17e6089b06ed87f7455022d093db287f449eb231b50f7e835cc6e3a23392ac48a2a414460c7d04be82ecc17f260e50b57834bc2e5e0b2f068e8c07c7af94cd5b74a82b543daa0d65063285e94deaa68d584c48374c8eaa1fdd2cca834cc6f920da93e225bd56176671550b57834bcbaaa4755850d8246c1a361ef30bf98202c2de6084b0b459f5565a125a44aeaac26243fba0a5d042e85d24165e3b2f068e821842e5e4955a27888c72e2ab0989282a87f7414ba085d0fae85d24765e5d7104308b4242de61ef30fcd8328c928217c3119c831f4f0aa0bbf053f8327c2efe231d0423820ecb95221ccbc2ada15490aa0ceeb42ad188490ab0be31e0e9a2c2a0ab0989050d905043de617490b798b42471e17795b4ca98a12af2b2a810b8d8c3f43de61fab364a5ae561c960d4b0f7985fcc14561fab050d87e6c113617d513ef8328c92820df919be88ce2b32b5c9504c45a6565c2a27213df85c65613122a810b818320c9df26159187e5ba5613120dd334c28b4242de60bf30f7985fcc3f560a1b06a587b6c3fba6c9506999725611ba7c44b64ac26241ba60a5d1f1655256100208d5041e8360411d20ce9057485ba42fce178f068087c041a7a1f3d3c7292f94a62a5515044282e14bc2a0af7258ac315419a20804a98ac23541b4a0b650fb2837dc3dee2ee5068a88052aa2b0dd3270a85f4c130a7be504c4963942f065e1505c48d7945dca2de4af0ac2624f50a1748a70ac374c1a667be52c7297114130a1783043085e4c19460d89046a8374c2f860e7305b98308c1a4a17d50f8782bdc1bee0d550bac955a47cf25f3904fd8391410760d07183e87c1418f209d11170832528fcb0a5506025ef961aca178304f096a1297cb68e5287290f92a7cb0c85061182a8a87cb0dd3048791394b5ca0d3305d99839411ee4ee50627957c4143a256917a299b9494920a630f7b83194162a1f44a772c26241aca4f6504a959b96189e55f1050e8dc12b5cb0dd307398308cc8d20af70627957c4143a256917a282614b7e22ee518bc837da89cb098505515e396160648e4ac72c2784b88968e5844285a8a91cb40e524329439613c24ff0b072c2a14559140e584c48359412a6576527b2c5c4c8d0a2ee4abb2c374c1ce61f22a3b2ce13450b97b65aa228369413aa0ad50f6a839941aca0c650bd28d2a43fba0d9d0fae9819416060aa30fcd8316c1cb61ef30bf98282c2de60e4b0425823ac3d1650652618975c4a8ca1f4f0fbb87f3c179e0ccf04178353c169e0acf138082f8c3d260c271554990a2a8cb48652c328350c19be5a44ac32c5cfcb4896865842e8efa290cb0c4f06a18243aa0cb6a853b2258196af4a098f061f91a92bf4b1fa72638820ec3fb62f44abd2d7a943e9e1f770fe78333c3dae081704678373c105e0d4f05a7830041b127645056787a4c143a7c711a1097aa417c644f115ce85b4c3f4e083b05e39f8a2bd4b76a50fb48383c8d4976a5b95285f9c152e46a5adf8826246d9659451d9785d22e54b0d8905e999c943fca0815060a824dc3d3e099f0baf8237c103e176f3b2282e7c3d260a1d05f198296868216d30fd3820ec3fb609870613925241549672586008362411aa6e250620824c41a620b310b98837242e6e097705bb820dc2fae7645065b828743d266fa9067687a942d4a0bc7056c87f54107656213e545b89610020989046a820f4ce8a170d3be287ad4157a17df049f82204127a173d0b9f8307c3ede5c010f798392c2d96092b06ac82074b4d22b0336248ae1448ca0b852c38836bc18523bf507025df1613125bf12de28313cee8a5944ade2c300411aa0c3d05e9907142f7a17a30fd18318c1566089f05f782874f1e261b10fd385a541076434128c287f6c19326068a0e2dbb14107e0a1d3e585bb16100208d5041e9f314b28a081d067482ba4151e0df70f7b89904b4d20b85057b5f31613124cc505479dd12998b64c52fa294c145e8964c5840082354107a0b853fa2833a415d20d3d0f9e9880415ed7f45bba282622be8b0989252487bdcee8b3b2f2ba2dc6142e916745bd229d914121e0adf06df85afc177e0cef070f9651411aa1e933ca2915149cd2178526a0834ba8a8b5d711f6c5e516bae23e76aca2c2a8c3f360c5b072d8db2c3de617f3050585bcc10961e8b2d225d916cc8a2e9d116e599163e060a832d425e91650d60cdead22c2004131231b51d9b820c47dd61748a122c2d7418e57c45a5f885d22b88b098904c29b02497e27e78aa22c2614d81209891c2f9f9e2b08b0a1b1ca58c392908b0dd304a58fb541be609730bb985aac1a496f85860083534169a0a0d18d259e161002083d0474833a42eee0e85061c5ce1615ea2a20a9c2c5af41c260d32a1c2dfa149b0a30fcaec2c7d6c722a7c84a6c2dfa142e36089b0f7985fcc3f160d4b38345a616130a5d58a4c2caa0412a5718584c28db2aa30b08d50fe785b94e1e17e85874289184d3516e858bfa9eea29d0b1e8d0b4682b043e420b80a342c2e24f50b098525f856a16130a36aab542c2004107a09b506da83232c50b0a830f8188acaf90b08db066d85fcc1416091b05259f412c90b080104a082d041599588584c487e6c10b60c5b052d87bcc1be617f304058392c15560b5b06558356c10960a6b388256c1613122df91984836a44ae95305868e88512c60b0d2d05c19a6a2fa0b70690fee574161372494906dc534161c960d4b0f7985fcc3f160bf31a4483222d20b1749062a85f52e20b1763068996cc42e921f9505b88c4d42faa0945058455816c2923b36b302d85244369460584a083142f40b080104c4820f415020d11058885af4625a17d0be02c7fb410020989257c82e249df208810fb78345487f21fdd050d8246c1a360b1b0f7985fcc10160a0b0b8582e2c1096168b073585f5449920a550b6887dc42fa20a290f8450fe68bf21ef312648374c2ee60d732afcc5f5449520a6aa2fcc26241ba61f8b0fd585f542ee60e29052e834cc2db61f0906f99b5c29df3083d06e985af41136) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5df104cb5f8762fe2521caf0ec5fc4d7d96e1d84c4823541b4a16e50fb282d942faa0c9f0bf783454e43b2db90ba454876eada4becb10ec286c722a4754be0ec286c1c36091b068d82c6c3de60df30bf98202c14160e4b049582aac16d60b5b056d8362c1c560cab06d58212c11d61e9b046d8296cb7db0e6b2a4a5afb6e6da4bed84c49afc4abd953ed86d495db2c7db0d433dd450fb63d1268290436577b614ca7468b6f6c30f417a617433176557b613120dd329d685f4c2d46085b052d8396c7c320df304058282c16160d1b0f4594524aed956ed844585a2c3d161ef304058282c15b60d1b072d9c0a2c5db1f43046198ea2f9db0c01061e87f6c184e0ca70520821f447020e0d0b6c8340ad1db170b0f8587bcc1be60a1b0fcd85b6ce0515f6d840085f4410620c210b6855db6d6da0800b3b6c7e6c14b61ef304058ac72d6db17d1230287f42e6db39810f7982b6c2f3a4d6d052d8202c76394d6d971e82a8aeadb39090fce8b4245fb9456d846a82f4c3ef21ef90b5a821e43d863898b0b6c96045e11416d852388524dcd95e6d85818f9dadcdb257d0f44539b6131217490fca85f54162a3318bd36c2fcc1136586cb536c278c6ab14a6d8bdc98392e4db0c01061e82d341a9a16f5057a87fd4101a2740ba36c374cd92a71950699511b62de6171b2c36c9184ef59686d8ff68aa042e060c830fee8226c54ea17f306a5966529f5b17ed3bca5deb6691269a8abd6c374c2de60bf30f7985fcc3f361edb3e7a5ceb6181e6a20a9d6db6b41cba1fdd0bf5837cc1c356dad90fa8bc229b5b17650b7282d3aab5b1fed06f683774b7e2612d0400826241ba6572d0f7985bcc1c961f4b0495833ac16b60adb05ed85d241a660c23065187dcc10b60c5b118c837cc2fe60e2b04f58212c2e9a7f2d055482b4417020851324282b342d820ac10bbc87b5416117f2d841e85ea41c0a0b71060182c4aae5b0801041e8374c3dd61f9b198c8328c2d463ce906118fd8451520d33073e85b6c3db60acd06f985fcc10a208cb05f982e041ae20ad10bd4584b618aa0a551454887d449916e2d86e987eac14d61ef3040582b6c14b63f68ad16c374c2fa6422ca516c3264a0d1722d84c49a414d72a3960a116dc0b42fbe173f066f94c1489e22f45042e910b62dbe231d04ef560b62d361f9b0bc185a8ae05b09892df893b342e920ca931e69bf3619a20c5506e98377410e673cd3de6ced3c766e0c0925e6c9254111573cd968483424612963cd84b782ebc10de5305227889194573a2f450600836241b3a085d0bd7823d4a7523fcd050687e9c1482083b26d48ca929d9b0e4b04a58352c3de60df30bf98222c3f360b9b05f98b424766e08313a66830bc9a824ccda4a08288ae99b0801046882e041b2209910f9785cbc165e16af3742834bac19b0d8905e997934153a1e9d0bef82bfc10de6e9506b28319413fe1eef32a698c34ef2a16bf042e85efc17c608f5068e8274c4ef21facb2a6da3541ba60d4b0ba585fcc14160bf306ed8b4241a660c233db257936107a0dd33586822f413460da3071e82cf43fa60c330657829bcaf92644d07258352c3de617f305f98b4249eb23ed4b226d1d543fba0d9d0fae91e343de6088b0fc585a6c3eb6678d0bc1827845de64f5922a496912cf1b0d65072951e362de6092b16849a61415aa1ed506b2831942f4a17ff06f787c7c931a17830f4d8266c2fe6080b05458312cb489498d8400826241b120bd3177987e742e920ca9066887aa43d265605064582a2c1be617f30565838ac109608eb0b8487cc43d620cad05c083464191a08a1070285f0c2ef216912786820ec3ef61fa711d08334c10521ee31fde53c361b120e7b10e6820a43dc623a123d48334ad61b4cf52c86824bcc619530dbd068374ac61b39610b5187e6c18b60e5b0f7985fcc141616f3042587a2cfaa9590da4869a436ac123d1ca486c2004107a0dd304da85ed41602093d0b9e836bcb9ea170d310690034f41b0e4b0ba587bcc14161f9b06ed9f3d2c41b0dd30be9821742dbe16a3072d8f8641416384d066887a2c1aca081d0fe885cfc10c2495504ef50036b5ea1fdd06ce87d74ccea173f3d7a831942f4a1f6f060f937d43de62f092eb8830a45566246515c29b124b0e14df584c48222c19960a2b06f582fac3f36095b2e008346466021f63277a834a452fa0bf90be853bd613121749072e93d64141216acbd7ac96048ec95af586e98286c1a361ef3040582b6c14b67cf5a9f2834cab9eb0cdf04f09e91299eb0801041e9ff5416020881049e85cf41b5e092f307a8278450d560f586e98337cb2ea0a1b070d8246c1a360b1b0f79837cc2fe6080b050582b6c1c561e9b052d839ac2f060d651fb487c542faa0ca3062a837e4457e3400acbac7f741b3a1f5d271a999d42e7e17830b4d87bccd0ca5d7104ef9ba142dbd667586e983594ff6a0861203a82ecc10ba17b3364a85b7c18d60a6b0bf98202c13be08db052d820745c860e5306518211c142617c3041d8873280eb66b527da5fed61312385f340485d229f6b098906e99fad43de60adb34328bc241a6609df0b6f830a41c520d29052a820745c8617d50423831ac14d6083b0bf98202c1096168b0f8485f4412e2175126e05fad61ba61fab0bea85dcc1a664a710b6d59ad613120dd3066a824542e2a1f6f0ba48bc2419520cd10f5482374d0121ef304ef834cc10c2088b04c587e2c3f361f5b0bfa85b6c2fa21f0906f985a4414f21f910f98826c41a560ca30b6f82ab4100a17c30b968394c17320a132a9a82a6419ea1eb91f7c83932aa6b0d89061e893e410761f7b11d0924d61052097b06bd828ec12760aa707138340c10f94e3586e98392c1296174b0f79837cc14161fab0b4d87e6c3eb6175b06ed85e0c1aca58351fb4530d618460ca2ba1ac30043fb60cbb128a510d611ce0c7306d9560d61ba617d30f8a85ecc2faa0e530bca85c4affab083d06e99de5499aa0e4b04a58352c2e961ef306f985fcc14160d0b0445828ac13561fab05f58286c3f36) (ReplayFast.packedGroup 6 0x1e9b133287bcc2fe60daf0fa582a2c18d641a31a008315419a23b3704048899a834708d50614961c4183e17a50bca85f541a2a17150fb792404125d6aa38bf8825a4103a54c304c282354115a60a306d28399418ca0d650bd28233c3ede173f060f969a4e147178505c2977f2c1475cc30467826241ba652231a0085d243de6094b0ba58262c3f1609ab0fd587bac17d60a1b0b4d87e6c3eb60df3050587f742f06178b060d8376cf44609b10f8487dc49c4617d50439832541cba6e238fc882b329c470dd30bb9838941a6617b333c65e88e1ba635ef0bea82c544cb60d32a911c2624a0461fdd0594829741ba678230f7987eac2faa17732cc05e08e1ba60adb12648ff7c2ee655f8a811c262414360e1b048d82c6c3de60df30bf98282c17161fcb056d82b2c1c560d5b042587a6c11b60e6b0bc192b0ceb860e290f845d70e1ba61f710fe29f30c3ede0d193f6185f54112a0d3306718244c1ca57ec3846a85e541c4a0daf0bdc99e34170a297d0531824bcf1023ff8a561c23543eca0b650fb78307cf9870d1524f85730e3dc2385f2661d5d14131174c38b719a9b2a9870989065482e24130a08ad24615a30e3dc26c08a461c23541ba64f83050d8386c12360d1b058d87bcc1be617f304058282c3e9616cb055582d6c15b60d8b06ad8212c3d3608db052d839acff066c090f708233c2f0617933c21834cc5e120e550bea9990c3eca0b650fb78307c16e209132b6c5990e84860b71060f9290c1c8a5878a521c374c19c6678d07398328a84871f090bd4826c419a20e4504a282564124a7c05060f5e10e1ba617d31af299e342e260b710fca9be0c3e117f838732835942f056f839802826c29f0709890fee83674175208dd06d487aa413be17f521c183994c7071ee1340450e0e1b1208d5061e8374c119e67030f798222c13161f8b0fd585a6c3f361f5b0bc1835942faa1f09070a821cc3e6209b1069985f44168a091506a2825142db6169133c6824bccdb20ca306f98284c2f0a17c30b558249417326f030b5c826e43e3208990b9a9f3b410761f7b0454924d2de0709fb151c820ec194e0d02b381c392cc406686517848311c2dbe0bb3051d85cb411ea1f4706e385e9c8a060da506b294ea42e7d4503861e9b25410d60c6b0535837cc2fe6080b06c58212c3d36168b0f8485e0c2fa21f3104d885e4c2d220a6d072285f343efa0c12b101da19488594203bc0182ad4468a0e7b0bbd820ec3e761fa70bb3953f2f0070c3d180182f4ad00708d50b8682e0cf2b208cf0b72835a4c7fa47fd3efe53ff6a7fa0c1d1232895a4afb947fd844283214150a0daf04978ffe4a7fb0c1d15c258ff6130a55fca1fec5c748bf97dfd8bf6973d2bbfb08d5045a832d4186a6b0caafec2184183a5e6ca2fecaa0c705979fd86e98392c2e961ef3050587eac1bb62785042a834cabdfb0d7d0bbc5bbf618020c270693820ec3e761fbb0b9d87a242d1217b1108a5cbf61ba60e551c9a58bf62fde0c9f048a8dfe2b9fb0c010fed82f1c43e20a40aa7ed752417a564fd860087eec18f6083b059d87f6c148e3f98a87ec5a8c70da37690fcd5fdf62fe2511d0f7685fb43fda0ded30ae87f64187a0bd3348692474b7e2457d3f3e836f4177a0b430f59826cc14ae087736f687afa8afb08d5063f82dfc3ffe0dbf0b728350c5bc62d593c785f9f611aa627d3bde8215c2f6e1e8f041f87cbc2f7e0e7f3cf8930c42d7e1785243e589f611aa1f17049b8303c133e179f071787e7c11be0b9f0bc285b941a86487d96f18211c1c8e083b0f9d87f6c184e1ffb17a295f72ef7b0c0121de87e0410820d9736d48305c132e0b97208e98ef62fea669ca1dec2354f97a0b770b578293c3e7e0a7f0bbf82efc2f0a172d047a85fd4837a23812d2c8b732837b08d516f18211c1c8e083b0f9d87f6c184e1ffb17a295f741b4a1f6505b285fbc8e3a0c9ea15ec2c541a657cbd846a85b94917a170f06878223c2e5a08f506a185fd489e20c4ca45ec23548e7a0b2f0f6f85adc117e178514c28bd141a86246515c295f728e7b733d2e9e832dc87e26e8504db5ccf618020c3d043a82b7cc7da0ddeae9ec2354530a51dd289e832fc2e5e2f4512328ae142f0a57dca49ec309c3ff657dca89ec919489e22b8516f1834bc131208d50bc296f7472c217492bee8bd1471ce16a3042d8396c1be60a0b058587a2caeda0831055485a4418a2273b17e35e0f61ba62f090699839cc3f862db8a81ec235417a60b33044982b743eaa1ed3155488732afbb0c01061e826e4dde20db8adeec21845a120d09070488c746706266506dc85bcc3fe60cef05d785fa43de6080b2a8e95eb411561f2b04228fde2a3bb08d506a18e81410860d2f065f8309c144e0e270bc2820ec1476093b0fbd8281c2f0e1f670be385b9c1af60c0705b38ab04ac12098906c48235417a639610ba4832a41052099506ae839449aba589d106082ccc11260add06868a8143eda0dad0454828d411e617c3069182a8c175e0e5b06688cb229abb08d504ca83944b13a1f7922b68224c15ba0879051a8348c11e5615db88e87d3c105e1fcf06e78205c199e1ed70fbb82b3c179e690d072795a744e020c2705138389c1a4e083b051d824ec3e7608470fb382b1c2f8e0d7b05b385cec923a16cf047a96fc43d9e17f50b968293410c2579d84c483624eb3a0829065485b742e920e4b0f798342c11161f9b2bb682a8c2ea273f0bacec300411aa09952c4e8224c15ba16ed0b5185a8410b60e5b0520837cc14160e41058587a2c4969569dadf89c272cd3b08d53dd49ebc43e6a0835049a8211c188e0a47041d828ec16760c2704b382b9c11ce0a672c4e82b749639589dad8e82f4ad13b0d0b044595db2e13b1ecf0bfa82354923a16cf3dd48369419ca176506a782d3c8e3b551d16849f472b63b0db30b7194aa2963b0c3d0449823cc11a60e23164c5f476131225610fca8ed3c162a3b14aa8ec5bcc17e61ef30bf987eac1a964e6ca48ed582479d9711d92c0911b2a23b2abd34869f872823b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x504b86e99812e1cba0d33129a82faabf176073215987f729f17080104c494e2c14620e310b518316c2fe6084b04f085c22a717788b1e4093accb316758b1b4891c2c3fb9758b84c48374c12920a332f4585a8ab317098906e98f474109209490419828cc8d165e8b8fcd8296c3de6080b040d8346c4381468b841e82a8c66024c8b0fee8286c12361ef30bf985c6c11d6305d0b5e5322e632a1ef30fb582fac96520e5cbc45c26241ba64eb31b488f2043fba6f0b3a8585a8c2fca2d1cb785c26241ba6470b04a4828ccf6e5470b92c09a194fc395b0b84c48374c9f660c9d04c48374c8c160de505f28345c186e690aba85c20f42d463941062d82df42fe66dc0b485c261412d217d50fd5831ac3de617f30b798212c11d67bf1064496ecc1111460b84c29682af417091d14425682e1002098906e9943ccb5e60d110b88838042e021f8922f99ffcc95e60aa30fcd8296c3de6080b056d8346c1a66097304b487f72ffe7083d06e985f4c10ba5bf3055182ff42d7a6ef30f8d56fce107a1f9b042d8316c3de60df30bf985c6c1ad608eb0b5e8200c111a179d0fba517ce107a0dd3051e9ebcccee60dd3277982a8c1ce60d330b6d9bbce1be63e14a779c216c1be617eb072e82dd4c1e57af384ba8e1b2b5e75cf306b494bca95e7083d23d98374aa5e716a3062d85fcc10965db2ae79d63cc2d461f9b052d87bcc1016384d142e8aa82b1e70dd305348afa41ce6218ca879c22b4eee560f38fcd8316c3de617f305b5823acd365777386e998dcccee717d32db951dce10e60dd2bdb9d96042d455b7386b496e241ba608733c5985a8ac6e7098906e985a8c3f36085b062d8296c1cb61ef306f985fcc10160a0b072585c6c15b60bdb04f585fac10960d1b0f45834cca4e64a7306b487f741cba1f89142e529ce13121789072e549ce84e60d692ed9509cee0e6080104c4820f41a2217110566825d42d7a1fc3221985b5417ba1f72b839cf58450ba1fdcb039c346c1016168b221957ece1b660d952c4e53ece130a3c8106b48933473d947b3873982ff454e95bb3a74282002d767083d06e98358c16c65384b1d9c5ac4170143b39ffc8fbe412995db384008262414620e310f84556ce10020d4104a0839e2f3670bd306b3910d2d3670bf50446526ce5c2a2a8105df546ce1a560c1b05cd8a0f4100a0a22b759c350c12994eb39ac098522ed672579056e8224c3ed946b3846a82f4c14e60db306ca85b8c1b3a0c72b159cd984109542b384c4839248866088b0f4587bcc1416081b072d98fc2f1671f9b052d87bcc1016081b05358c6342fa940b384c494fb42e915f3386f987c2ade670ca31cba85f52ee674d3306c18a3643fce09cf0b6b85c6c113630fd0f7985fcc3f560d4b0f6d83594e8d94d339e409d4ce1aca39ecaa99c7bcc3f96092b05ad82b6c2d46085b062d837cc2fe60acb07158356c11b662330be985ecc417a0c530bdc85c4c16f23941051e87d041a31623384c4820f41ba60d3329d6825cc1a520c532f7e8338a8867080104c483444162217d0a419c26241ba617e5061b96f4a80671fab073587bcc14160b1b10865df4e7c820e4aabe9c7f6c148e0a41040683532b7a74a590ba75af4e12ca76f0a5e9da5643fb973d384968aaf2a7a70c011c60830f287a709890bea83454162a1749178485ea2aba70dd30fca9c74c2faa08dd215e5a74e17420aeca4e9c7e544f0971d38fca82dc42f5161d386b482cb4fda7294934d457b4e10c22252b769c31942f4a0cef070f82f8c4b624c7114f556b4e1b3e0abf3fbe52b4e48c20e6521c282a6c76423488be69c27541cca08cf0ba785f3c2eee09cf0567834b4fefa68d3869682e0c2e9e17cf0bbb8273c9f597f53ba618274abea708d5061e832d4166a1ed304e982a4c59317b538f4982a92b6a70801041e826d4176a0abd054b87a7c2fbe0e3f058082204127a173d040e9154eab260b2d24619114c2e7e0d65372987f74709a676d19809b6b2dca70dd3050d8386c12360d1b058d87bcc1be617f304058282c16b60adb06c58212c11b60a5b07359e10cc8d236f105515114eef26605306d28399418ca08cf252487dbac0a708d534618233c2dca53fd22789c84aef2708d5045a832d4186a0b35298294ff448ca7d932dc482354c7066d92bec9c23541cca6d938467899942f0a6b0caac9c23543fda173f05969924c1b4a0ad506848399418ca17a5060494c14a7fa246522788233c3ede0c1f2dd1899944b621785065a968b4b0c6616d2ab15f24e783a0af5111c835b4a751749385cc820ecf4b16493846a97c4c18aa1f9506d78307c2eca53fd32b18f9e43dc208ceaf89c30041b1208d53a0994c14a7fa246522789958c3dc208cf2dd1899941b5e7213065a830d41a6a17852d16824bcdc5a17d5048a87dbc17c65ea937d48e40c10521fa70433831c410760a3b0f8382a1c178a17c5052282ce419321e9328345c84e9ffa4a4906dc824bc3ede17e9048a8a68488597413846a82cd42e6a1f35041a824d42dca0ce50bb28233c3ede0c1f0f7082dc41bba55630ba8833441b5e09df0bfa9cf8c2faa0d9d2af15cf8e3f560a6b0f798202c15560d9b052d8328cdec60a22aaf1c36241ba60bd3043982454cec6092f0f7999a7415560adb05ed85b7c1a660a7337b187dcc14263dd904148328c10b60c5b06f985fcc13d6084b056682c242d221f3104549538e3ef608fb041d828ec12ce086710ec5238e17a60c270713820ec12761fa705b388762dec70dd30be1839ccc6c61f24b3b1c7e2c13961f9b05848328c1a8a17c3061c98d8e17321f050b838929412760a930b538340aaac74bcd1d9b5958ea60a246522789618c766e088b0b4587a2c3de6080b050587d2c1b360b5b056d82f6c14d60e5b12cb9698e2faa08d506e9836741bba08730bd4834cc16e20c1f058987a4c3ee617c30611884941b5d58638600830f419a20daf04ef85fd4129a0af50b7a821f4783a0a412bd1c376412462fa5041d893e2b74708d50fec85b945566178329fe891942d36) (ReplayFast.packedGroup 6 0x17c705538351c16ce0d270fa69e5ec1462501abcbdc7fb4fefa5bf11bcf8b3b410020989046a820f4187a0bd30bbf8328c928217f50be188ce418fa0e7d043e99aec3f2216af0bc2986ec1b660bb338dd825bc11b20ab9068185c6414260b931bf78327ccb760d9d2edd87bcc11161f8b1d9b85d44185a0e2d0bc6825b410da1f31058482aa4124217490b6897ccc12955dbb84c48392c3e9616cb05559c872cb770dd30fae835cc1c5a0d330ba88df22e3770dd3316d8bda2c3770d8904c982b741a060e2d0b76823643f520dd0b35dc20c411160c8b0f79837cc9ab54abbae9d9caeea60a412b046a830f417a6172304ee998ac48ca5f5337c2832d41a6a17850fd38219c18ce083b051d824ec12ce09a7047387b1c3e5a17f52b789bacc15ea16f51e0e821f417867ced0711836cc2dc64244ae9dc2354dfb60c790ff6835dcb7e2177f0bfa87e4410ba513b05c2984eaa277413b309dd56b412dd413b8600970ec13f61ffb151c820ec3e7608d9049187f6c100e0d07072387ee4129a0b050b7a87b4414815c3b84c4836e413723e790bf4823643eb20c9f29e985e942fde09153cfe85de42e920e2b193098bf2dfb708d523ed85e143fda0d773ded51f6e3fda16aebdedd41ac8bb63ff904dc82e643fda5bf104b798b6c10ba0dd31fce834cc3de60c2319ac5176e1ba60bd304fd820ec12ce1fed2df885dfc2fea4cdb04a6836cc15ea16f505d993d6c12de62db06998308c95b70ca30fcd8d2fc59d962db84c48376c6f920a0b066888b2299b717f504a68a8e415ea16f504c98388cf9d968db861e827ec2ff6083b059d8309c14ce087d04f1930a29eb70c011ffc8896413f608d90491820ec49f21fdb04a38331c14821f4d0f68838b416da7434a6adc33ac13d637c0aaaddaa6cf4b64e5aa2adc259c14ce0db30b71930a292b7098938c293d642e91615b95408320c2e06089b160092f4a9cb717f1042e9a3541a966a491b655e96e100209890518838c41202501b3c0d835dc143a412b29829566c3fba0d9d0fae998ac11aa172304ee822d41a6a178515ce89194df0a7c932fa987e9c10ce0c67041d828ec12760bc70b5d823ec3d8e1f2d0bfa95bc4a7521f6d26d4826b416a208a8aacdc2354107a0e1b048d837cc2fe60acb07158212c3e121ed50bd2831943fae0bd72d3485e1413ae1f910bbc825f41a316a9bb1598200411aa083d3a99944741aee09012ed987b5418ca17a5068e82f5c3fae5a690bc28275c2d4629a10fc88216ca1fa0df305be82b2c1a31771b840082624cfd60a31071882adca036681b368d9746cea660d7720959106aba371fed2a0d5b46e180208d5061e9d06c3fda0d77047a94c14a45644f129d48b6c4a7fa2b9d123282e14141a0c0d2fa98290410fa1fa7043385a6413c6083b051d87ae42df617270bec82bf4b0e216cd26d45d06ef036541b86bb913c48837231d0f5b5e06e1aca0c83380d5a06e1a3a261506bb5c06e2e06217ca80dc2184bfd60d77050e8be7abfd70d650ff68322473da26f90fc559faec7d67f7ca3f5c211c1c8e083b0f9d87f6c184e1ffb133258fae2fe26ceaa1f5c8c74fbd708471366905b2dbd709a90bea537ae13120dd334f585d241cba17d30f8a9bccad3d7080104c482e242e2a0b912fb685f542fa209f9281553baeadd65aeabb75cf57c194556eb852e8cd64685a08531b7656bae1312174920599a27461fa08531a5650bae1bfa0958be75c395476f95ceb85d287c92d9d708ad3875533aee14608d4ba75c26241ba65bf1310e8b4243fba7b65184e8ecdae1d7476b17a287f6c1076084733b582074a60a0a7f16f185dfaced71fed3db551dae103a6d6abdb5c3594b6d72a81064185c0c113630fd277c85fccdb5a0d4b2bca5b5aed2d61f9b0f7985bcc2e362a8116848b474c8d5696bb1d587b5419aa6bab2df891dcc8cd65305209594ff448ca26652635964aa8cd7177f053f8b78c108e0e47041d87cec3fb60c270ffd8999412de4c6b86518374c1846604ab235c2354df5616af0bbf829fc2f0a2de32835c211c1c8e083b0f9d87f6c92796fab846a94c148256662b37c285e142e5e172d05975aeae5502089b0bf991dcc459963abacd58aa042e36089b0f7985fcc14360d4b3436835943fda5794acd5da2ac14fe5bf13f48826241ba608470723820ec3e761fdb061387fec4cca096f3a55836e4137257dd24a485fbc18ca6e95339585f4c9d9a6fcd0ba45d2ae11aa0cb5061a85e14ffaa5a2d33955a2ae11aa612b045a832d4186a0b850bc296fc4c19a5a2d3395924acb255672b84c49b4ac2e920e4b06a587bcc2fe6088b05f98b424766e74cd04185b4ae1ba60cd1062a8df24e79a0d33046e9ef32b2571faf118e85eba92570a47059d8299cfea5612ba982998aa825708470523820ec1676096705338ab04fea5662b8600830f4a7fa24652915826e42dea7384a915c3004187a53fd1232836e4137253a9060685e846d51642b85818350cc0560d6906b287fb473d9702b9a6682622a05755b313d0580ae1aee09693fbe5ff2eefa63d60afe5c26241ba609e506f282f942fca1717061b85fdc101e0a9f052f8257c1abe0b2d36a59172c160655cb06a19d52aab970d9f0bf69912a8b976ecb06cf85fb4c8961f0305418b85415360a0b06059052abd970bed2ea55bb2e11aa170d3fa5832d4186a0b850bc287abc145e0d692aa585f542f4a1fef3aa583004143a25690f498bd147db21ed33e3887e9c10760c6504c382dbca9d24a2d0f5c5fd2eea960a1d12b48bd1490661fef0bd2825a42faa086b06f9838aca7fa4ffd06dc828bc2fd20978aea5c260cc8956d4b846a85b94ea975e590faf5552e3f56086b053587bcc1be6080b07158296c2d46337d13e05052e1ad261491b555792e1ad24e4ab725d592c13114e4b8fee896f48c95564b864b82cdc2e91464bba259e8141312524b0bc499812e497614904185492e1ba60e5d0be98262419ba0a4906d4898a2e897085d1b768328ac89709892d85827541baa1ed527c582d24bf15)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a306d1838cc12660e57063b85ffc165a09690ff6835941ca61f5b1a5f97612f9af080128338f2048aae6f573fab9635c15020b2d3bab5635e100208d52b239655c13020a772eab9ffeafeaf0de7046b9655adeaf0c97059b9655aeeaf098939ab8352412d21fed3a9985c0c19067a04b9abc2354ac8e5957053b913ecbaaf0da50fb282f5c12d21fed32fd976ca8aaf0c570fdb9655eac8e0d690400820f4165a4a9734cb8360411d20ce9057485ba4141e098f0bc787cf4f32e0ccd0f8785fc411aa1fed06b296fc410ba6a4733b682c0cbfce1fdd3432820742fea1ef305158bfe411ee178525cb82bdcf72e0b6506fb99e5caf2f7587065159e5eb32a08dd24225ee5e876616f5057a93d6a972f0dd33ecb835cc8fca2f992cca5f65e1ba60d33145485b6c18aa0cd106f9834ac10097997858785cb43e1d6997af4b87fb496ce08ad33b59439a832f0b7f0b96831fabd2f083d049e85cf413be172d0b6f87fb4d2ce2abcad4bc2bb43e761fc6a54bc20041312083d04569879c1b0208e9067482ba42dd20a0f04c785e3c3e7a1f0f0ff69ed1c16060d6534f39d05cde2e468529d65bc5e11aa081d39368211c1c8e083b0f9d87f6c184e1ffb3c8b8999415ee55170f79828acc1ca08f70bc2941aaaa2f0e4b049592c54bc297917846a87d9416ca1ef706fb82c541ac658d90fa287e54115639152f0a5d85ea0d60e4d0ffa82034418239e906dc85b0c1bf652fb051d8294411761f470be682eb43f817417866682174103a726d0423820ec128e0cc70fa696fc4ceda5fe70bfa9179abfcf0a1b070d8246c16361ef306f985fcc14160e4b049582aac16d60b5b056d8362c1c560cab06d58212c11d61e9b046d96fb28bcf1fdd0fae89cbc105969e7846a82b94163a7deb39365879e1312083d06e99759ce1ce093d0b9e87fb41aca696720198e134a75a4e670fee8843416520e29140687bcc2faa0d330fc587d6c2db61f0904a9837cc1c4a175b0b895c39eced67f7ca873c2004107a0dd33f0e977b473da3e891cc082b543daa1fa52a9987f72b6cf4eeb26f58c04296cf2abd0b818320cd2ce436795408ce84c2b55d678bf887fb41aca085d39e985c0c1906696726339a1b2d2cf0801041e87ad4136a0bb5061f824fc160208813d335399e1a365af504059491c14b60aa2bd33c2c0cd5455a6787258352c2e961ef30bf98282c3f361f5b044d8376cdff54c67850d8246c1a361ef30bf98202c2e360adb046d8296cdff55067846a8313c2e7e1f5f06bb87bfc2eae1f3f05ff87ffcfff60da5057287d9416ca17ef064f825a4bb4e7da785969ba52bb4f0ded3ad382cb4fef975a7841e8374c814e17d3058a91a9c467209fd06fe82624165a5bf1231387bcc1c960aab0ba487e5416e25ceaa353c2624107a0a7d04be82174165a5bf12a8e8b424c14e1749072587bcc1a16088b0515822ac3f560831056285f542d62179516e45829e3f2a3b4ea053db09c125a5bf12b1392b6c10020dd338dd9d61c1ae60e73042a976ec3de6088b0fd59a49c12960d4b3d13837cc2fe61ecb05f9825645a120d211d9b5a49e100209890ba49b89c1be609f316848af4c681d6e27846587b2c2d566e1cab13d909c3de646278fcd92502f44f080104a58352c1be617f30b5582fccb9d62d090bb88cf4ad84f0b2d2df888c6492826026b213c26241ba60e4b056d82f6c5e1217493e75834cac04f0dd306519c6eceb0e0d7307398cc643de65dbab3e3def1c115a5ec6bde3c20f41ba608bd065e87a8c13460da305d1838cc12660e57063b834fc1bfe0e3d059e87f4c186617ff04df834b413060bed2aa49ff2c18a55ec7bd239991cbc8e564720a398d1cb58e0c4f28a356b1ed18e0dd51eb08392c1a96174b0f7985fcc14161f9b0fad8226c1bb678c7069685a8af18f090f066f9bfead18f60c704878337c165a5ad2b063c34b4be8e3a0d2ac357d1e1002083d06c0823a419d20ae90f9e9ed1e1aca384d35239211cbc3973479c5e8e504bc396347bcac9b51c121e098306275b51e9366171b044d87bcc2fe60a1b06a58f584a28e0b2d30ad99daaa28f0bbf069698e1a828f1fed0bf682efabc8f0c8f05ef82afcab0e1efeab23c5a7cbf956647840083a04d70d7a478400832048f0d6a47b1239491c457a0aa2a923df61c1ba5624784c48374ca61a5af50fee83174501a676d0ba4834cc15460c5513f4946ca908f384d29d682e4413120b892b769a3b452fa5f6d051596bd43de6210ca3c3c2a043d2e55870bab5ae1e10020981045b9561c1aed63878b9f9f01c177d7d87bac3835cc1ce62da10fee5d61e7fd20dd2aac3c34b4bd956587ac4382184990e0d2d21035a61ef50e096706b3820ec14760b27055391a1c10fa3c1d04868248c11b20d02a343c22644ed97a8785e98ab04f90e0db32e4385b8c11ce32a904e95f21e1a46503cae43c2354bf660bd2a643c22dc1ad20b2d3fbe82c0c74322496ac43c35a4165a420705df822dcfefa0b033f0390ff4b7e208d5060e94ff448ca2569133282ebcea0e0cb50bc2933acb45a0d2f38dd8328c3f3634bf168e5d41e1ba64ffd2e829bb4c1a5e0cef374a82454ce5617d327669bf3461017e078bf8837b47212385b3a755d81e51c23581040082624e496560504688334417021e9112b05881e3e1a3bd2a103c5fb4f80f644b0f8182a0c5c2a171b0f8d82a6c3de60df305058222c17d60a1b0fcd8306c18165e4abffdc5c34165a44fab7fdc374c930a2a8106a996fec1a660e73045156fee107a0e630b5e82ff4114553fb847a82074559943fb859582aac3f0a0b24b6fdc300450c20a41203487beacbf71f8b052587bcc1416171b056d8336c5502446935d98254afdf708d5057d827ec13721eb90bc283662cdf708470723820ec3e761fdb061387fecba0952fb8600827ec3ff6083b0f9d87f6c1c8e0a41040683932c9f7506b118e513ee100209893215835a4ee360ccd2aad87bb42fe24abb04308bd143fc21fdb061d838ec2e76083b051d824ec3e7609fb04e387aec158e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e3114545987e16062701042e8309c144e0e27041d828ec12761f7b0fd382c1c1af60b673a0fc26241b1208d506e982f4cc16e0ca905c48e60410521ef304ca87d2c3f96092b055582b6c17b62f0905dc9cbf41a660a73239b836741b660daf0b7183614d1520a130f4987dcc183e386d0b5185f0c16e271d321fd9bcdc2d220c5b051a9fbbe2fe608a904258b7ba9ddf0989065482e24b6a566ef84c485fc4ab5e446d3d369fdf41bda1ef30bf98220c3f560beb06a585e6cb7e217493277de3bc695a689cbc77cfeb4fda558ef868b830dc153e55ceb877c2004107a0d810474833a415d20de7046b85fdc1ad20e6504c4823542fe26baf058187b84b75e5bf133c287bb413960bcb0f7985fcc4ad20e4b3ceb9545c18b6174906fb82bdc19521e9320b7c3554194617c306ce8e8929cdf0c270713820ec12761fbb06bd88d143d124ac90b445c9be1002083d063c92ebc1b0208e905748379c11ae17f706b485fc41cca7baf0f7099e1413960dcb05e587bcc1be617f3056d838ac18b660e517fc984dc19457baf86f696ebe3dc25c44b5d7cb98414714baf873285fc412d275af068b830dc153e3af91130911b2eb5f0a1d32d7556be95a67f7cb2d7c2004bd5e79af84c0926bc3dc23ab4a4d7c7e2c10961ef30bf985c6c18b626e0af57c200413127aaf054083444162231710be85eabed55e43cf3fbe5aabe1002083d04da82ed416020881049e85cf4ca5e1f6f2d949acbc4e020c270493820ec16760afb064387e9c110e0be3345497cbe180208d5150287a4c3d2a0a4506e282f142f822f00b597d8cbc3dc268c3163e9330ac65f0ded1232904ac3dc25e2f0445820c43f226fceb297c24543fd2402f05819a59c1bda25691232904ac3dc25a2f2f17c7bccac5e09df0bfa96bc2ac5f0d890fa4830a4c9263400ad17c2624111609cb051587eac10621fd1061c85f54172258630bfc85d2412960b4b06f98202c3d960c2b05ac85ee4c1ca79fca017ddf3c825629a137e7c5b7c5c8609debbe7c9c04184e083b04238a6842dbe53fb04ef52f3e609a4203046a54f3e5d5a2345101a50f3e48c20a9b05058302ceb9d4dcf8f4985b4aeb9f330918085573e75f21fab0f7985c6c48c24158b4e7c7eac18d61ef30bf985c6c48c26036bf67c378c3d320afcb767c347482562db0bb67c23543fb216e506a19e53cc69e08d521a7822d4196a0d3505c282874a60a412b3ea7823d45b62094d0600830f448ca0c0d05068ff3410fa0a410fd38219c13c61699041d828ec3d7216fb047d85c9c2fb20afd2c3887b342d9a2618b1a7c2874e575434f850e984aafa9f0bd304fd85fec7db268db041d82cec3e26455abca7c362417a6089d054e85a743d3a099d0bcb836dc151e085f0bef82bfc2e6608b3050e9f83c12d20b2d073f9893cf91e17beb127c2354130a684f045a832d4186a178505c2983343e5e086f042e956b2d09f0c01061e9d63c2fea738f0f9782174ab5a086f23f588364129a2a390b7a82bd41372087d0fac8bbd2e71f506b04a685bd415ea668f34c79803c15263758bac7d4f5c2f4a0c65058f87bbc98e237a0b4c7c3004187a1723151c8e7a410fa09b905138368414760ac706d394fc2cd1f0c011ffc8896413f60923041d87f6c198e0a410f68838b2f91f08d50b91823d4463a172d0623828ec3e8e0dc704d38273444720dc30bc29175ac11f0d8905e99f5dc113a0a9d0b4e87a74133a179706db85edc151e085f0bef820fc11fe0aff0b7f85ccc13fe410f28878373c103a1fed046a9375c986e0ae531eb93fdc2f7d510f87428360cc3a5410faac385afafc1f0e7f0bfa9183c10765cfd0b7a96ddc1299460f846a830f43f7609fb04238253415ea16f53207821f4c01e7efb04dc87ec4116a1e88b207c3004144e0d27051d87cec2f8e173b108a823b2c01f0c01061e85b6412062369052053fde11aa0c3d047a96ddcf1ee72f704a683034141a41f7045a9e7dc10760c272e7e821f42f6216990436836e459e20dc6bcfbc30f413f609c705d3836e43f5a53d31ee6507de187a6efd21f6821f42f625cfd327e820ec724209fb04e39b7ec19fa1facb97bc8e04ddfa238104c68309c144e083b051d8271c2f8e086d0544823b2f1ef0c010b9182934169a0a0d11c08250c184e0d27041d87cec2e8e1ea70b9d83734139a36cd06e156dde108e0c47041d828ecb9fa0dc70bd8821b2faef098906e9900dc193a6177068b830dc2fee0a9f0ba787d7c1d0a0d8304b290562c2ef4eb7062785cfc2ffe0d770bab820bc1d0a0d692d38941dce4ee0a7f049690edae4ef098906e983334165a29e10fee9fb4c51b22859169685c6c1a521ef333ac82fac10e60ded3815541debb6e0b2d23db8a3642e361f1b0f79837cc3f360c1b3b7551eded35233090b79827cc3de60df30fcd8306cc7e143b7bf698beb451b15db784c482e2411ba0da905969c6dc14fe7ed3044183a0c10ba2a74b8dbc3334fda628d9142c85c6c60221ef3344e53ade107a0dd33a5b8268c1b460e57063b85f3c1d0a0d8304b28294c3eb61ef307258f584165a57c8ba5bc20f4ba6e0897069b85cf4119e0e8506c1825943fda5336b05bc5a8c816f1f9b0f798317468016f3784c485d4415521f0505cc973aa8e6f0cd1150c5ecde11aa1f35041a9e6cc5c821f04a99bc35a4165a43379c269399c62195d378400820f4bc6e08e9067485ddc1d0a0d8335e982f2c2fe60c5b059685a8ac26f0dd3069982dcc45995e37840082624e46e0d11058887f9c1d0a0d8305968a3841ad217d0b91bd6f5c2dae0e850ff6835a4165a7732b61bc25a43e114c3786b294f5ae86f1f8b04258292c3de617f3050585c6c15b60c5b066d9bfeac06f0bf33f2c500de3fb265d7061887b9c15ae0e370b9b82edc1cee0b772debc35943fda4dd70bf894f5e130a7da6b1ebc24b486ce0985155e5775e557a4c6730ad5375e1baa0bd52d338f582cbaf098524eb5175eec2e64fabcebc392c15562ee4b4ebd3eb4c89549d7841e8374ccf8e170d3e6b822f4197a) (ReplayFast.packedGroup 6 0xdf3044587eac3e161fd10bea85e542da18541eca082cb41ad2f500eca0c23543dda1fed0bf685cfc19bef1418b728a6145e8a76cec8a0d8d3cb87de1418f5f9961c159dc1418600830f43d6a1fb5043a831d4166e099f041f828fc167e0d696b20f96043ddadc410bf89fdf41bda7a6d0732911b448c208832df885fcc3de60a9b06a5831ac3fd6179b05059b92c181634891808993bbb8830ccf0bf8ab103d8836207170e6b10611aa7f7d27d687fb41bda0b03056f87cfcb7e216e529d482185eb022ced06ef8377580820d9d042e821b43f5a1f3105f1b3e0418ca08eee020c2f4c138e0dc7041d828ec178e096704339dacb9f03080104c4bae042e920e4b04a587bcc1be6088b0fc587c2c3fa20b0904909587bd703098949c087bcc11161f8b0fe8b4e0615520b08c9c0c2004107a0dd30b7982b6cc84e0d33397e88ce4681e0e7d0fa892b7c1701f581b99e87b7b6b030bd305038f3e4c151e581f44085fc4fefa69d7374a9887416060adf06d285e943fba0d1d0fae9f2c363030c0106c4821042f920a5705ab8265c823a17f1374a85e941a3a7d4f20958245c7cf20a174c40a5a061b2e231d05cb69a062e5a6ecee340cb78c172d8681846a85e145631ba81d6809f01c102e1fcf066782f3c3dae0dcf7f006ca061b120bd30ff282054182a1f17049b8267c1cbe175f5640ab4043e9dac81846a85b94f80e0b9f06a185fc4143a6e955240c31942f4a176f040f82f8c3d2660a4cc40c2174ca99e881e4409b7fc11bdc881e040a2206ee661f570fff82ddc17fe09ff0f9fa44038103af0136ff87ffc16ee0bff04ff87cfd5801af01b6ff87d5b9e030c0f0f478363c109ef3010fec9f01c1a1e08d50bf89fdf516026e95058185b9418ca17a5598062c06dbfe0a4ef980d56bc3eedb301868e93b83a6030cb70f5f836fd7a01a3018fe782f3c3dae0dcf48806f4062d7ef500ee80c23fc9862794f06e76b4071a02b200e680c2e0cc8958d01942cbb803ea030801041eab00522020b01044085cf4119e0e852d7f8337d9202096506c190cdb9203173f5700821841cca68c338ff644074202e10184c29f01b420309857f0085e4cee65fe01e500a58055c0255af05677b80652926f28d700c2354b87e0da5067287b942eca68becb00c2184ab5e0acf3fbe82c0c2fe25bf1310e9a6141b4a0d1d1a8f72806faee082f0430ac806d35224610b8d8226c153630fd0f7985fcc1416088b06a58302cb609ac018fec8261483fe7d770430997fcf80eb80128a3913ec1c220da529eb6e006a7fe1703064190d9c550243ff045685c6c3e36089b054d913ec3de60df30bf98282c1b4a0d0b0445828ac3f560beb0fcd87c2c17360d4b0f6d8302cb6cd53ff84568aaf4a1cd43ff91e9926cc7a824f58b6ffc3594fefa08ad2eeb96daacbff08010580822042e7e0d6536049c7feb08a1fdd38c29fed283ff08d50bc985b948dfe0d433b7fddb3c5e8a0a1d12b451bfecb0e0cdf2d7fce83416066802a57fc2004107a0d810fb4823a419d20ae90b7485f9c11ae0ad70ffb8283c151e098f0bc787c041a7a1f3d04c2903feef7e1eed343f85ddc82fe086134d482c0c1b065e6d062796ea4131208d5073296fc4cf0a09cb05e587bcc2fe60e4b3ceb8316c2e920df7065485d943d2621452a8b905bc15ed417f846a9823c2f26647f06f685fb41cca090f2e1f833942eca5bf10f7b837dcf3ae1ef304e5822ac12b667850704833147ef21762b23fc23543dca44bf214f8243ad0ff1fd9303f9823c2fda54beb03fc7fb42fda0c4f2af88243c530a2f44bbdfd92fc2eee4abf04309fafc189e45bf31df83844877e090eb1dfc3594b88943bf84c1940243fba495b0f79884345e121ed539a3516fe13120b893fac92fc41c22090f04c195bb46a2a5e1cbf5fc23542dca098504c49e82c8d0a5c45063287bdcd8925cbf048752afec11e54bf04c285fc4b7e209e12e5fdf0743fba370b1b6588f2aa97f76cf0487592fe165a78bea25fc3784c60978bf8bf883994b75d68bf84c48374cc17e0c9d2b9f582fe1a2e0c37054f8257c2e9e0e8534e78ebe2ae7f0989041e8374c827e08bd06d182e8c1cae0c770be787c7c1bde0e85059696fc4ca7e68c30ba4594fe1002094b06a5934141be617f30b5885aac17e63fa4a09fde8fc3fce0e850596981cc3fba42b3044183a0cf4097a3f84c282cb4c47e0d3704679a30cb985623fb74a85b5c935e5db2ae1fcf204a2be08cf0bbb87f9c2dae174f0be78287412d20b2d296f826149fbe7f7d0581904ac463a1ecea7efc5b3c2fe27f7d05818200418020c3d06e985c8c13ba5bf112328ae748256530537c29da7c3e5a17f529d4829d415ea16f5043e8f074148257a304108253c95be2e0105c0831542de61ef30fd587e6c2faa0ca304399c6ea95bf176106c899aeaa5bf0c01061e85c8c13ba09d52e3885e94fefa5b2905a782c0c3d267c7115ce82f8c825668a937c29da7c3f4e0867041d828ec178e0ca70b939b57c3e5a17f529d482bd42dea7a29043e829043f9a0bd906815b57e18020c3d047a82534141a0c0d0520821f414e27ecf0b66829b2a2bf083d06e983a14853e08bd065e824cc1cae0c77059e87f4c18660b2d050e9717c10fe0d692be482c0c82566548ae2fc3004187a172304ee8333412d257c9058183994979e0b9d209594c143dc25bf134c289194df0a2b9d3b4f87cb42fea53a9053a82bd42dea3c1d043e82904104257a3053782004ab120ddd066883154766e55631da78895419161ff10f79837cc2de60e0b06d582e041b222f850f605da7e2d8e1ec7041d824ec12ce0c671560930a47f9a1ed30bd69f24a853f0b2d39379c3bc1ad208010732963bcf35e0801384f82a0462e24432a44fc918451c1709f8400820f4cdde09b505da82c041102092f050e90c7c2dbe08f504ef85cb4dd9e27010613820ec108e2acca18fc3624115a751f29e7939bc4e01751f8f708262413be17f5330f93bbcade240b706149447e680217490f798252c11160df30fe887c2cac3f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf411042ebcc4419aa86916cc8ae6446f3e9140dcc8d36b411a9d99185b8be58583221ef3072587d2c2d960aab056d90f4c19a2783d06517064610020dd3044587e2c3fa22e450584833443ea24941065182514eb0e0b810739827cc6ef20b24c348eca4411a9fa91846aa4a4495fe8091066f832dc132e08bf3c77aca46159e16e570a064a461b1208d5041e8374c117a0cbd06d182e8c1aae0e77059e830cc10fe2ced0414839ec2ef6083b0f9d87e9c2ece2ac12a7e85d943e3e0b71189a82aac2d561eab0f79837cc2fe6088b04f985e6c40a9809186c48235495feb1115b8882a5c2e6e1f6f041483394bd51b711846a9fdf50622db113c7782bbc2d6e0ce52f5488863b623eb117988bd043d62308d50b6785adc2dca44faf988cb3b5d222085d064a826ac3de62f0949c060c4618020d89046a87c4419220d97070b98aa5e8222ced067283854f1de081774888305dbc2217190bc282ecd6b021f78f488c20f460221f9124a08a264cd75b111d20882a5c1b2e7f7d1676bd044162a09153c77b784611aa0c3d040b85b94172e2465650887bcc11161fd10668925041946582d050b85f0c18fa3c1d043e823644549ca11841e830f41ba61fcb049585c6c15b6642705dc834cc2d7a4737063e8285dd8233c1d043e823651823092311527d0461ba690611da787bcc1caa2818d208c2004107ac7e133acb8044136a0bb50b9b82c041102093d0b9e9154db282fe6104677804613127f7d3f42b5f84769e09a9062a8ecdd0bc21e8b063e8282c46720e5b24a075f8611aa16e50bb29829c169dc7e186c482354107a0dd3066a82c54122ac8e13fbea7b843de61f4b0b6587f2c12560aab0b8d82b6c5e12642705dc9fa142d7a0d33239b831f414e685e10f9a85b9551c21ed705098ea930bc30c0106c4830f448ca26b91e0e821f410520c0d069885cc43dae0dd7057682364178e09b7041d8248c3f4e3724cf70c20041802098906c4820f4187a0dd3044587e2c3f361fd1041882aa41b520cd10fa88bf1c92820ca305849d61c170217c307398251413e60c0b06f98282c11961ecb0b5582a6c5c4a7e850b5e831f551c22465135c8f07410fa08290606834c42e620dd7041b82bb45b2e29c4d470c9b9411a9c8e186c4823542e6ed94104148233c1cf6097b06bd85dec10760a3b049d87cec3f4e0b07071385d9cbea62ac12a7e820d42eca0c1f05b8be585fac21ef3044587e2c13961f9b0fe882c242ea20cd10651835141b5e17c3061c82e643e09fd6186e98392c3e960aab056d82f6c5e1243d306998334414e60daf1eec8284c3ee617c3379b7e5861ba61fab0635829ac3de617f3040582aac15b6084b052d834cc161209450651839cc5c49fe6184c4836241ba60bd35d90832a41712aaa10b6f8277c2fea90610f7982b6ce5fa17d50435831ac14d60df30bf98202c1b3a085d06c58212c2d160a5b069987f4410620a730ba882aa43f2216a3065182c24125e0b030be187cc41362b0610414839ec12f60b7b0bbd820ec14760b3b0f9d8271c158e0b470bb3a968360c308d504caa018320c30989044587eacdbd61fd0c030c262411aa0dd30fe5824ac15560adb05dc9cbf42faa0c6b053585fcc10160d9d042e8212c2d160a5b069987f4414e647370ba882aa419460daf058485f0c1ce60d850f98b3684106a17654f508307c3ef62241379b7368617a62b9d6cd0820ec128e0cc704b3a96863e9a0db3061685b8c2f1a0a6cecd0c23543ef61fa744d082ad4733989a184c4831ac14d617f30405836741096168b0fe8820c41552169121d467a8611aa17350bb28307c3f2a0b710bea831ac14d617f30405836741096168b0584820c43e62169104546aa86199a08f55c50bca8611aae1c104978277c2fea7ba9067285d943ede0c1f0ff487e5416e249d30fd5821ac3de60df306ee87f2c1c5617eb2ab18397419a24a6cdc50c362416060b8d138082134184e0a2707138349c10760a3b049d87cec2e8e09c70fb382b1c2f8e0d7b06a382d9c2e76082906aebec843ede2e61069c87fa4125e579d25d47ec8617c6c520dd90c235417a6de210fb78339417c685210b6fb94844e020c2707138249c540a083b049d82cec16661e95057d8321c3f4e1f6705b38221cd15252a92f977948682562de304ef7148618e256c8c290c3174131217491a008252c3de60df304458262c3f160ccb04e587eac2f16083104d885f543f2236b51f6b778861312d6210bea87eac14d61ef30405bcb046801d62184c482e55f44216df205b83174a23dfa2184c483335d8420cb1416085d246802094b0f79837cc1a16088b04e587b2c10621fd1062887fa4187217f905ac7b0861ba6bbc10be982ecdef820c297ce0824bc7c320d8905e9b870416062701052182a8c184e0a27071385f0c10760a3b049d87d9c2dce0d7b05b3a7f0410522ac122c4836cb3f830c3d05498224c10fa345d2e437df06131282c10ba48d00412961ef306f987e2c2f162d14dde0c2625eb8283c10ba48d0041a96174b0f7985fcc141608ab04ad85cac1bb6243ec1e0c374df382092f3cc0b87043de60b03056d931a41545f5c18fcd8216c3de60df3059582b6c19560d5b121f7e70617221fe904188222c19160a8b0f79837cc2fe60b2b065582f2c566de1c1b1de8277b438308d506e99457c2e6a0935067285d943ede0c1f0f70ba30565820d15556085f5410aa0a5d069982b6c3de61f8b04558256c2ec65b30d560c262414d6080b7960c5a2c4369b2c1ca60a0b049dde1f956c6082c0c716982c19a0087bcc1a16088b051587eac106217d5062885e5410aa1fe916e465306162a09156c608d0043de60d0b0445892d3b1834eef05818ec53d1830d8947a0832a49dde0b71058189c04184e0e27041d824ec3ef60d7b0414836742d46386d062d85a44fddd8f4184c48374dba820cd5068a82c54122a17491a008252c1696174b0f79837cc10160a0b044587c2c1a560c2b06ed87f4417720d331c3585b442f320c04eea0c262418ba17491a008252c3de6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ebf05818c40c10ba2ced7488bd045e622d0f16cb8822bdb3221fd1041885e142e3e1751066885a4418de3b2917a28c4a3ca130c01046a830f594121f690f74827a417d20c0f070787a3c3f1e084f6780b63c41bba1f770b72823542fda7f7d0581b5824172a1f95062a82fdc2dee1e9305c297503ac1308d56b388ed3d81e22ced7488bcc4419eed9910bc282fdc52f20ab8e504c362417a6cdf10fe482054182a1f17049b87fdc3d3e099f05af85d7d650208d56c78837743e9e16e504c4823541ba617ed3fbe82e7c1606a7f10439b59c42f6690613053826a418aa1ef3040f8ecdc135e1fcb059587a4c2eb20c8b05c285ee4108a5d4106f985fa41c560cab0fa2825e42ede1719071769fc611aac0f16878b65c4199a2ced7488bd0443fa21f9f0717bcc442ea20cd10bfa85e15b32209af040f9ee5c3d2617590ff097505286220c0e6f8c3004187ab9f10f5a87ed410ea0c750507820fc1a7e0b3f6b206e7c61b120bd36bb882a742d3a1e9d04ce8215c2f6e0a8f0bef82bfc2dfe6c090bf69fdf42d7e0b036c78837741b9e79f16e808bd143fb60c3b0b9d820ec14761f3b04fd8271c3f4e0d8705638349cbea6fcf16078b65c459da1fd1073f85d442fea0ca30be1838b3f9e30dd30439b59c410ba60a705ca831542f7e0b1f0437823d43d2617593da987eb4157209c5332c6e3c761e216beec78c374cfd0a78ef0b8d99d643de60873198c6c3c67a06dd00e878c374c19aa0e551d26a418381e3080104c4b65c46632504b0fe8820c43de60e55055487d445f8e32a0ebb8c30f417a6ba710f5185e8c3f46086305ab825dc2f1e093f04008262411aa0d9d36049fdf49f5a0ddd0581836fcbda6d1716cb887f4410620aa904d4833443ea22fc705c085bcc3de633193c7787e443f9e22a90b728db63b2e3088b064587bcc1be6171b0bf59fa1527020e5ce8b8c374c10ba08736b389d7c4ceb21f95062a87eb4fd0a089f5cc8839bc1b8e1fcf16788f9e3ace30dd30be9821cd20c217d50f798366dc961ba71840083624107a17f1360485fb5d7620b032be492bfcfefa09b505da82a5c2e6e0b010440824f42e7a0cdf6ca08233d4382fe61138087e3555420e1506138289c1c4e09270b6f820ec1476093b059d821743ef60c8704e387e9c160e0d7b05b38221c1052c7b10fb782454125e08d506ce9d07c2eca1f53060f829b416e21f31315982c238f6308d5067282f8c18e20bc51ca19a2a3d76309897398833351d62adb1066a8395413520c5548308ecdc3de61e8b06cd8282c1cb649411dca6b6c61002098906e9a46c43fa20831055487d445f8edeb1257faa6c4769e0b810439887d42de5a9b1854b85cdc19be5b536ca0aaa84119d91b186e98322c2d160df3040585fac14d626b2ef58c26fc11aa0def06bf83394dd098eb1f85882624107a0dd36c58a4184ceb21ef305958366dc96217d50fca826a4766e0c8b054587a2c1be617f30505832ac2fd61e9b072d839743fa617b3257f82114928216a30fa2825f42f0616bd79508337bc9630a6b040585a2c14b61fd124a0887cbb1630b15048a9412c137e0caf31de835fbe1630dd3061985f4c1caa4aff116685fcc17e6084b072e85fac1be60c8b0fe8a6e44152e1737066fbca85b28208cef398c20041b1208d5041ebea4411920cc96aa882af41c7e0b010440824f42e7a0cdf2da985b7db28208cf7f308277c1c2a0cd50bfaa7f44166a17350f9a820d419ca17650fb78307c162a091505b8824bdbfa20a73046e9558c2ea20cd106d7a10c41b3ab6310f798222c3f1609cb041882c242d220ca30f98835142f8608a9061c9d24c3ef5b631861e82f4c15560bdb51188284c152617530fb98dca42f860b99379b9ecdc160e0a3b05138359c10fa0ac306d9688c6187a0dd324718328c2f860e731b949bcdc17320d074a18820ec10fa1fa71ab4650c612460d030f828c5942d4d843185e987e6c18b60e5b0f7985fcc14160aab042587a2c161208310f98825141b3a16911712822a4142654e2efe8d62153aa19fd190a289194573ab5d10fb782f8c18e28bd153e8821753aa1a7d186008367414daaf510b7a8f07414821ea14fa8930d41b5d8bd184c487e6c10b60c5b052d87bcc1be617f3040587d2c16b60adb05ed8362c10960a6b04d8b4e04b4c5b5d184c48374c162a09150497bfb443f360c5b052d87bcc2fe6080b0fa587f2c12560b5b056d82f6c10960bcb053582ee5d5a20d32ff68c26253aa20a737e688222c1516168b0f7985fcc10161f4b0fe5824ac16b60adb05ed8212c17960a6b05dcbab46b4c647370554836741b5e0b090f98835155ea20c391e0e82e653ea1fcd184c4823541ba60bd30fe8820c42ea20aa9066885a441b5e0d8563a887bcc16560aab47a88328c108a17c3073987c9417322f371cce87e9c10ce083b051d8259c11ce0db3235982b0c783a9f51861ea304410f9af51857a8278c14d98f51846a8374c1b3a0ca30be1839cc7c4a3de4e3a8c23543f1609cb058487cc41a8a0d9d0651830e42f860b99179b8e6743f4e0867041d828ec1a0e08fb0f82828d411519d5186e9834cc15b61ef3044587f4419a25796eaa8c2004107aa9510474833a415d216e905c7b65463e020d3d0f9e903fb52a308d5041e8374de72209a306d182e8c167a1fd30619826fc10fe57c91676a59447c4a1f1f0bb2885154ca217cf17a2a45032ca30aab0f79889534ca3214515ceb91441bde0be337d4831c578a222550f7985bcc1b3620550645837cc1b560c950fc899aec14ea2924de28c3004769e0b950fca831541b3a1f1f0537829b43d267fa918d279146100209897fc8a4184769e1ef304d485aa42de6090b05b58ecdc19160df3065587d141bea0c19041c832841701ff91866a889543de616f30fa58366c40aa0c8b0545837cc2fe60cab0425a6e4444ce08010ff8835c4fa920cc4cdc8c200413120aa90fa898ecc1611f391bfbea3644117eeb1104419fa14f4da446d180885fcc3de6689d063587fac2f3634acc6c8de3bc59da) (ReplayFast.packedGroup 6 0x80104c482354187a17f13fbe96fc416063bd30ba4904ac132e0e4b06a59f53c3de617f3044582fcc48ca1fd10418acba41b2e2e450fc882e04182e08d10bc2a1a05a5d1b2e9972182e5ba5d3087d04dc82364142da2e9f67487bb59e02c1417440aca0598919ce9b4ebb5d23d9d30c3d05e9a8da42f7a1fbd0bd187e8c10c60ab30b59825dd0ed2a1490fe7a452591d20d432103836fb91d30c01046a85b4c3f4e0a67041d82cec178e17fb05239081c1b7ee76916768f3b416fee911055785e141372306904069a74bced30c7f047a9065c1699876984c498c14fd0a78ef34d4836fc11360c7f05818e64c16fe17f321f5b8da61a967c44d1b4c26241b120bd34c3487f243fca0815060a82854126e0c0f04cf8397c3e66b4a90fa7ad9242f26ac810bf682624187a172305cf8350db4d20e1117a287f6c2e765bf1041d87cec2e920a07042387a9c3f4e0d27072597d4c3de6088b041885a4574d2179f0fc8838bc15f21f79047e8270b74d32de30fcf769a6131217f12df885d241c960d4b0f7985fcc11160bf30fe8820c598d20801313e8b5f4132247eb05c082344135dcc69840082354199a2e450fc887e7c17020e2f0bfa823442f0a7b9704d7761a769520988cc34c26241b120bd372d482a742d3a1e9d0bdb87a3c107e08ff056487b251f527e85044d85fcc1cca0d4b18ff85d231f530dcf4ad485e4d27523ced1de985afd71e276cf17a287f841cfe0c3b051d85eec2f8e17f5047687db43d260bf0c9d4c5efcfefa3bd30b5fae3c4ed9e08f517a2828443fb6083b04dd8271c10da1fad05f1839c32b53d7897440796a618020c3d765487ba413d20de906c785e04137acf015444823542e46a2a90fbbb2aa4199a2ced1e76ba44416060cf70bc282ae413f60dfb0bfd820ec14760b3b04b385aec1c0e09a705338ab0413a616e304e18e94411f2099506a872aa62e1e7f7d0bf682c0c1a1e44f116f18223b455309893f428226c2fe60d4b07328fbfc2e91eca984c4b0505025217937c54ad2a6fd0a171b044d87bcc2fe6088b06a5895d3f1530c0106c4aeca412621731043b823242d9217f104c49fdf497e20b031de985d2482560cb707258352c3de617f3044582fcc3fa2972975888b78c136d972984008b914170208d115ce911c50bc1bb2984008300413120c3d05e985fc4fefa4bf11de985d250d220e4b06a5ab2243de617f305a185d0c11860bcf30908222c3f360bf3172287f4410620b817488825fc2ea208d10b4882084115e0c6f11548eca42fea0a4117a285bd43e326eb31d288bca4188d8129f440ab8a58f12b7890ff6b8224105dae2984c487f64fd0a69a9044d8360c5a5a17f306a58d6438c530801041e87ad4136a0bb5054b85cdc1c1e1e9f0bef830fc127e0b010440824f42e7a85417a808233c3dda0ded55e485e4c131217f1073285fb419bea1c17f3082ca4131217491a008252c2e961ef306f98282c1a16088b0fd587e6c3e160ddb0fe8820c4ac3e0c510f8a8e3341945bfc984c4832a41712cbc90f5a82a5c2e6e0e0f0f4f85f7c187e093f42a0bd404119e1eed06f6aaf242f260e6565046af263fda173ee5e4c30041b1288c90fc0821043e220891064882f242f920a5705abb23242f26cdc94324ad7239b931eed3e0383474132db5c9d664a8724132ec9c9040b9fa14f1de69a95ce4c2e5c60220d97058198ef4182dc9c98fec8350c82567f7d70e48b3b5d191e1c9e3408365b439308d5061e98c1477a62e1d040b8f4741b2e0b97060b9d81c2f0a0a17596489194f50e0967041d82c9c3f4e1f6723438e6753f82087d071a82364121a9430d964c2354740a08b90f9c8309c144e083b051d8281c160e1f790fea824135993420704cbb1324102e78ef34d4a5326172e0d970581a9a0389931fd906a1904ad2d022ced3fbeba32610bae9116f0872326db52e880c464c30f417a6c1490bde87ef42f461fa30631832cc156616b304bba3d252e920da57c44a85231e931eed74409f01dae930d1d06df65d2618028d490fe798c14fd0a78ef34d482dfc1b7e171b1808831fc16060d831cc985cb43de61fff06858222cf1e208310fd38299c18a2083b059d83904afa58d49d0a485e4c1b1208d50456b2824840e0dbf06a19e3c43f4e0867041d828ec1cf60a8704148319417de16952ed46452644a60b033fbe68527ac921ffee0a4c362417a6b48960a0a71243fca0815060a824dc1cbe96495b24c237dac931fed7440659262f26b2810f76be9250c930da550447e9261ba6c2490fa79fa14f1de69a9044185c6c3e3630110f79837ccd13a0b9b12bb709262fda0b9f06a1822b54902ca08ce24fd1243ddae8816624df01c143ad300fa24ec1241b4af889644087fb411aaf0490fec82b943eca0b6506f6980ac2fde0c9f0bf69d69be0930ded7fc46c126115aef897c44b22056f12ff896bc4b7e23ff131fed6c78820bbbf131fd963c4a9e23df1387896440b1e25af1297895bc4c7fb417fdd7898ff6827fb2f135a710feca9e26fff64146e3c4c7fb416ed87898600836242f26b589069882cc41b92087759c4839943dadb389bfbe831942f4a0b031de985f5c106e0cb7061e9bea448ca2b9d0f499bdc43d4a0af5198e6d6261b120bd3474482a743d3a08ff07328373c187a7f7d063285e9416063bd30f7782c7c2d7edd0105f18bd143fb6173b041d87cec138e1fa7069387eb42da60af51aea63a274512e68905e798c14f1de2942f344c23543fb27f7d063285e9416063bd33090827bc2e3e8691167682f8dd22208af0bc297e949b9da289fe449f34c3fb26586fe44c5c3559121fd934d4bd224a2bdac89bffd970fcfefaf48985818de7b69130c0f0f478363d9e021eed5c44aa225f113179350446e2261b4ae8890bf68343bd113c8895444c7fb4149dc889873287ddc1a860c650bd293b83211316e57044dffeccb0da0898456bfc243dda6c08ff84c30f417a6e50906de82ef416861743046187acc14ae087704c7830fc1bfe08d56c7882f3c2dca6c090bf69fdf41bba))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8176d9c82184130afc98ca3cc262411aa16e504c296fc5f9327f7d0430820241a122d09063082c0c13e60bf306f985fcc11961ecb0b558352c3db617490654aa6e58282d7b904cb836fc196e16bf70a075ee6180208d5061e82f4ddb721fa30431825dcf1e20b7f22be87e9c14ce17f5397e820ec1676f0b905dd82f1c2ff60e6f057682e147cf2314905f87b6e61b120c3d796cacd642f920b97123285fd4f75253a906cb82bd4e5fa3c1d043ebc2e54bd20a16d4dcc3004107a0c3d796c87ba413d21e8f04279ceb43d721f951f6cbc2e4142642eb0f927bae61b1208d50fe487c5c126e0c0f04cf85d7c3e9e0b9f0b728350c131208d504c296fc5f932b2810430820245a121eed0b79827cc17e61ef306f985fcc3f3e1eeb04658352c15d61edb0bfa85d242e9aa4b905c2826bc18aaf0b8d25cfcb6561720ccd397ebc2e4135e47eb3dcb9bacc1c5e0a7537117c2e619a22266d85cfcb645afa627d23f599bec135e176f062a82454e799df39d5ec85fb507b21e9f5d9c73ce7e5b21eb5054b85cdc1c1e1e9f0bef824fd8e73d9417f1c61ce79672098567806ece6130ab280ed9cfcb64130aad59602c6ace61bce4afee59cc20052a720a81048887b9c192e179704ab87a5c130af2d9569c87f9db07276cf30476b4e63fb2f5393b9985d5bea73f2d90bc9b60e55c01953984c4b38e43fb20e8560a0bf8e582720a490732976cc3f16084b0f7985fcc1036171b048d8316c48c277f0e09ce22042f26ba80ff1cfcb64152e0d370b9b85f7c127ef500e71cfcb650c721eb5054b834dc2e6e17df049fab004119d863984c2b050537b2b23904f38205d9102d4190bc9b60e56301b23984008262411aaf2d96decad0e418620a310718836dc14ee44fb06d285b94d86e743706bb6d0e611aac0810bc985b941a8698390bdb85bfdba02d8398430b016330730c3d05e9bcb652fb241ff0bd18218d39d25ed33c7894f5c10ce0a670bd2828ec1676089f06ce8371c2ff63e790fd6839bd310275f0cbecc30041b12f2d90498834c42e62097758ac76f662daea300cdecc265c116ed300d5eccf2042fdaddd941ecafb64119e17770b6b87f9c2e9e69d6c1ecc7da4101e0e0f7080777661d0ab5d90fb482f9c19ae080f0707956bb6bb3f2d96cec87ad4112e0a97069b85cdc2fbe093f2d7f767661002083d796cb340411d20ce9057485ba41bce17e7046b82b5c2fee0a0f7f6cc2a3d0531bed98feca1b642fda083d796cbab643d6a0abd044b82a5c1a6e17370bef824fd0a8186d9868b838dc2d3e085f04c297f2bd5b30801456c83205c2018ad9a57fb8403e5b30c3d05e982ef43d6609b3062b8295c3f6e098f052f830fc3efe0dff0596826141ad294d90b86aad6500b194d9e26c9823c10c28058e26cc20f41ba617930bf89fdf5813228592df88b42418c21761309085bcc13e60bf31c8087bcc1be617f30f7587e6c11960d4b057587b6c2e9a72fd24a088ce41cfa0acd042e82f441a6668d52cca820242f519b5999848a1646b01ab598f5f9f01cc29262071ac06cd663dc209e15eacab5641cee0d3f04df9db3c2f9dbd59861882cdc116e76cf0b6b6b56618020c3d52ac87ed410ea0c750b4f820fdac81a55986008362411aa96590498834c42e620dc9065b87b5c87e216e558acc2354187a0d1d12328ae7488e2087d1e0eb3964181a0af305768b65c7339ce59861e821f4783a0c0d2d4b8e5132cb3a659042fab2634cb308d56d2c85b94ed9e16bf70447696611aa0dd306e7a8c04159e1eed2e1f83694166a08350672ae6443dca0d4f2df88b42410120c610bb09fdf42de609f305f98b80416061ef306f985fcc3f2a1fab0fcd8232c2d561edb0bea9574c162a1ecf0ba8833441a6617f504a79bd8c1945c0599e40a01661002a399064082a0412221ee705f382c5c192e1797062b8395c12ae4433044587a2c3de60a0b0b8d8396dc7321e9779cc85d5cdab228e0f9ccc2354913e0a1d78a087f9bc7332e150b5168e6611aa083d06e9b1a64117a0cbd0f51824cc1aae0c77073b87e3c16be0d3f057f837fc1c7a0b3d0fe9830ccaf920b03774c87f6417060d8304df85ffd43321ee50f8e96ea4a2bda199adf883994cc121eed06f6956241952ff08f74cc5f3d6d3217ff0ff683594d309b699846a85b954d3276ff04df69a662fda240ae34cc2004107afc9906c087da411d20ce9057485ba42fce08d7056b85fdc3fee0a0f05478263d0533178f6ca87f26729320e37054f8217d9932ac99ab2385d3b99337e850b8d87bcc3f560e651d7c6526610020989604c8260418620a3104f38335c146e0b3706db87edc14ee08d52ff5835dd413290890b6b68266935e3f9ee04cc262411aabfc96314b90641b4acc196d8cb3c05f6321f773f429a6a41b06089b052785fcc3dcae368fd8cc23542dcaa888ed8cf050556321eed34c26ac6611aadd190fec85b9415ca1f6505b2ba204828e170d0ff685fbcbb4e0c9eee8cf3465d102ae290ff6820bb9a3308d50bc987b9419ca17657c8c826243f9e5bf118669e9b3f233a91905e79fdf4d1a678ef10216a4661312dc190f6b9e7c4169e0d4f0fa79fdf4b7e268d3434882c0c2e920e4b04a58352c3de60df30bf98222c3f561f9b05cd82fcc3fa2b2190b678374c3d9e63bd072782454f3fa4d41391685f4c9999b21984008b91417020d2106e98328c51520b7307399e89bb83309893f428226c2fe6e368e60cc30043f02d4196c348205ba83308d50b72b2323c8330c0106c4a8ba43f0208410f888224419220bc90be48295c16aec8c90bc9b3725d3d285e9040bb3fa41606411d065c8f474182eb2c93b038285b9fd30c3d2095bafa4132e7c0776208ef4c1b2e3d1d05cb8305c48ca760734c38285bd7d3080104c4830f42e1a0e113fbe96fc42e920e4b06a587bcc2fe6088b0fcd82fcc3fa2c68106cb8b914172e0b81123282344142ec5e97608697a611b29f50e2f4c31f49ed185e9b1829fa14f1de69a95ce48265bd3d3d1e9040b98c14f1de69a94a648265ba3d3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc3f9cefc85a3c3f1e098506b4a7de33bf3b1f904888279c2fce1717054b87e5c1aae098506b482cb580b2b9f955ec8265b73f3170d0bf887b85967208170f7687fb528f26da8d8fcefbe4192e0a0f0b4f87f7c1a7e09850596b05037df3083d06e9bcb6575f208bd065e87a8c1c660e5704c2835a4165ac05904309823c2f26b358dd7cc2614165a0d696fbca73e41002083d796c8360411d20ce9057485ba41bce08d7056b85fdc191efed8ce7cf016410c2608f727c85e4c112e0d37054f82f7dd2f1e4f9b04785e4d21f2b8f91e40a23e371f3f2d904ab87a5d80b276cf0f7087f9b11f3b0f906afb9de361f3ad79053ba03e321f30c310f73838dc176ee978c07cc35a5f932086173bc77de61a5aabd8cfbcc7da417ce0cd704078383c165acf010ff6ba5e4149de779f96ca2de34ef30d890fecbcde4186209c90f7382b5c1c6e0bb776bc9823b16f3b3597e4c7cde79af209e5058b828dc3fee1e9f062fbb5e411be0b2d0ff682615d101ed798bc9ab5e6165ae978e6bcfcb64c11e17933b67bcb64130a0b2d602c8f2050db2ab394cbcb3ce566b19979d5ec87a5bd2f317f1653c87f641d0a0e6548bc87a7d42f19179d5eca79e542f37f7d123082a6c14160c0b1a44bf2633cf30801041ebcb643d6a09b505da82a5c2e6e0e0f0bef824fc16020881049e8337dfc720ded50e082185f931ca79f96cb7ce578f21eb5054b85cdc1c1e1e9f0bef824fd8e7208cede3cfbae50e721eed4a3c87ddc3f9e) (ReplayFast.packedGroup 1 0x261587f20b17051b87fdc3d3e0b5f06b482cb580b2086179fca6d643e9df3f9e1fc87c5c181e099f05af85d7d4ef1))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 78, 86, 93, 97, 106, 108, 113, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h78, h86, h93, h97, h106, h108, h113, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2ab00ab4395a0cac04ad0456c01583e5a0f2d03960d96e0b2c032d0e96834b014b6092c012d0f16838b018b7868b028b4045a1c2c0c2d810b020b4005a1fcc0fcdc0f98379a0bcd0ee606e6c0b98339a09cd00e60f66f83b301b34359a0acc02cd0e66c1998099a08cd00660fa6e0f4c074d0da682d300d361ffc1d4d07fe835301537865302534029a1e4c0e4d819306934149a024c1c4dc1898089a084d00260fc6c1f180f1a1b8d05c601c6fc3b181b1a058d0cc604c6806361e8c0e8d034686a302a3701460e46832340918111b004603fe87c341e180e1bc3618161a030d0e860686c0a18121a010d0dfe0f06e0e0c060d05fe80ff068360a0c020d0e06830301037c1018001a1ff507fa03fac37e817ea03f50efa06fae05f419f504fa807d07bd60ef406f5057a80bd073d7833d013d411ea00f41f7583dd01dd436ea0b740375c3ae81aea05750cba04bac02e83cea0e75033a0d3afe0a7402750e3a831d011d43bfb06fe02fe867f413f803fb87bf03bf40dfa1afc0afd80bf073f419fa04fc08fde00fc1f7d07be81df021d600741fb507da81ed06ed705da01da876d41b680b6b0cda04da806d43d681d6be06b41ab5055a80ad072d4196b025a045a802d43e681e6b81cd06cd436fa0b7c0335874d034d406fa05340935e01341d7d06be878d038d606341a35051a808d070d7061a021a820d400683fab07ea03ea86f5417a807abf0eea06ea8175433a813aa01d587b5015f41daa197c06d5c12f835aa0ad5016a00bec39a819aa04d50f3e073ef046a006a819f43ea81eab03aa0daa82d5406a834fb8755035540aaa195409558055079541caa0a7c027df032a0d2a8095438a838fb063e023e8315408a810ab801503e540f2a1b94039587650365410fa05941995e007c099500ca87ef07a560e940695014a872503ef7064a024a87c541e280e2b0d8a058a81ef40628377bfc3a28177a0d15028a048a80ef601141dbd0f0a83850185706de0d0a816f41428042b0e0a060a866f41378082bc1028037a00150ff207f2c0fc837ca0be501f20ef2e0de41ebd02f283af0679606bc1abd04f2807907b97c1dc80dca1ae505720172873960abc0ce50272823903d97015e0e5e86d9416c8197b025e045e802f43e7806cbc1e783aca073d06b202b2c32c812ca01650f320732e06641a6505328099071960c6404650432801907e97e1b3c07a5059e86e902e94074b0ed202d2866941348034b87a901a94354a1ca4033d874f03294094a08a400a5e1f240f25039286c902c9603241d2506928149024970092069e814f43278127b07120312804f43448144be02241e3d0e12838f03096082400250fe283f101f170de205e280f143b880c7b02e20ce2868f414783d8bc1d880d8a1ac501620e62c1988047a04c504620e1ee1f440c3d07a2810f01d161b440b4501a2835101517f0ca204a2805143c880c8a1a458291001143f0a0f840785c3708170a03850ec206c2c0b08330a0985041e001ef0fee074281a143508050b0e420642812141108010b87c103c140e0a0fdc07dd86f706c14160a03041d05f05ee0682814141208020a03dd8777078140c0a1a040a05c0408380a0c0502020ffcc1ff00ff21bf905fc01fcf0efc06ee837e40bf033f304fc00fc87be41df00df386be02be439f205dc19dd803e07de41ef207781b79f82de0277403ba1d781edd06bcc1db80af2197904bc00bce1e780e79033c869e029e61c7806dd0d6e831e011e7821e001e43f720fb80add86ee02ee407721db80db9c0b70337209b90f5c016ec1d70157202b90e5c065cf812e022e401721f380f3981ce06ce4167203381d39c0a7002721e39071c031cc3470147202390e1c061cf021c041c800e43fb01fb30dec05ec80f643bb039bb8337013741bb205d819d98276007643db20ed806d9ff0d6c056c80b6439b019b204d98236003643eb20f580759c11b836b20b59006e0faec1eb80eba1b5d05ae01acf0eac06ac8156432b012b300ac0f2c839640cb034b3829600d7418b21d5c0d5d81570657408b20858095df002c0fcc83e640f3037320b9980e6076641b32015c1e5dc1cb80cba05990d2e052ec3330133201990f4c074cf034c0d4c82a6405303933064c024c8226401303e3381c606c641632025c03198746034640a3209180119f8786038640c321a180a19010cc383018320419040c000ce1fe80fe903f486fa02fa603e81de906f4817a067a7827a007a43dd20ee81c5d81ba06ba418ba1ce8045dc09d011d200e90fb407b4c0ed036d20b6901b40eb4f815a065a412d2085c0169879a001743f3a1a680269c10d000d21fa907d403d4c37501f3a0ba90ed403cef0dce05ce80e743b381b3b04d400d487aa41d500b3b81aa06aa4333a0aa802a9872a032a4095208a800a9fc1e500e52052904ce0494804a61e2806290d14828a006770e140614810a4105000530fe407e481f2437903d3bc1d380d3a03c90ee406e4c0b90353a09c900e4054ee029c1c9d0f6483b201b261ac802c90e64832703327c099001921f4907a403a486d260b4803490ea48352015270ca4024e82274129002930f2407248192434901493c049038920c4902240424c00903f120f8903c4004ee1b881f1d05c480e2076260d8805890cc4826200627e1e880e89034486a202a2405130e4406448122401103e1383c201c2436120b0803098742034240a1209080f1de01081e0907048182068260a0802090e04830201027038e040486c743fe00fe305f801f882c741be00be3e19f009f100f887bc03bc6031c1af10178873c03dc703b80e8e86dc41a380a3b01b802b88247432e012e3c02e03ce2011d0f0e0138c38e018e20e1d04380038e1fb00fb103d886ec02ec603b01db106d8816c066c7f826c01874343a01b01eb10758c0d6035620a1d010e0558e02b01cb1065887070307604b008b1005887cc03cc781cc06cc4166203301d31834c01074126201301e31c1c600c621a3105180118c38601862081d000e0218f820c000c43fa21fec07d10de8c17a007a21dd107f603f6e1bec05d10ce882fb00fb609d001d10f6883b401b4786b402b4405a21cd00cd181340234401a21dec0dedc1ea00ea21b5102f605a8c06a03aa20d510cf60ca8fc13d803da095100a80f288394606501a51052880940714706280228821443dd800a30fc807c881e4437201723c07203b220d9102c80cc8c132003221e9107480d48e0a9002910e4883bb01bb604900891004887c401c47c3620162203110e880688c35d815da051104880088e1e1002ed07088184068460a1002110e08830401047873b0204400221fe00ced81f802f8409da03e01de1c11d801da0de102f00cf0c13c003c21ee107700370fe1ae00ae10170873807db41edb03b60db682db406d819c38258005843cc20e601d6d8198069841ada0a60056de0260196d04b6805b001861fa00fa103d086e8079b705d001d0839b43b400cdb06d00d3686a8415400543e1ca00a6d065081280228401430f90079081c8404d8164380c8071b43a42052009218048078840c421a200a21e02200c6d023687080308604200821001087f003f0703e00de082f0407803b8306e002e0821b433801383f00e0003687b041d800d821ac182b000b0439821fac0cc1c01800e821b4101a002a0c328002821e41072007d6f03200d20829040480388304200fc083e040f00170380e0076041b02058007ad866006eb4175a01801e81f01d6034082a040500390306400240822043b58010387c003c041b5a070005ad86c002c04335a09ac01ade1eac0ead035687400340605000901008087800380703000d5686804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39a9851283494153e0bff067187f125d532d0905ca85a54132a2f2906d7892a43dd217e91f94830ba49530c95059c8b804185e16e51f94c7894103d2f2992c4897242cd20b390617828943c4a0d250fac835a411b20a9f040f82ffc605236291714cb7043f553629864a832742cba16430bb782454140a16510f68890a611e617b30b7585b0a60530801064e82b0c3ed60cb3045987eac12d60d810b2e821d418fa1fa314c849726100216c30fb5823ac19d60cb30b59826cc11661e8b06c587eac10360af3054587e2c3c160d811524830bc1a720b391424858642bd2176f05ac8207c118a16851d8483274152616430f218597414a609230bdc8291415220ced0b184a926192a0a2506b082a7c3db21619048c889842edd2849869c82ce4133215e9054f83094103d2789864e82a4c2c861e4311c4c597414a60c6b04d98286a4b130801064e87ff42dfa15fd0617859741a720b390fd5859ac2cd215e9065985ecc103e0d73064587dac17660c2506c082a7c13322b090bb74ec2612a21df89584c26e419861f791e84c25843da12d098600832745ce216690b108248452e20c2f0af487ba4103e0daf05b2897c42dfa15fd0b2e87eac18d60cb304d98322c16961f6b0af987c2c7be21f9504dc8330c2ef21f389ef8c5fc43e5208a90b44497c62fe22ef10f94822a443e316891f78cb7043de52ef19eb8832cc3de60b0b06c585b0c11d60aeb0b59836cc15161f8b046587e542fe23d210bdc87ce42fca0c150b4285a24169217849eb8c7dac7b020c7f0fb68263272e31629050e4a5c63ffa2c3098b8c27b414a5217186598282c2bb12e71859c830bc3ffa3a310b88832a4192a31b106d78b8042dca081f0470827441ae60b730bb9823cc196616b304d985ecc3f56080b0f0585bac2bb20ac30bb48a90263633d3106b48eac419660d7304708274275630801064e822cc3f560d810b2e835843e32087504ec8582c3c160d0b0b59826cc2f6616cb067585f2c7b0224409e98c20046c620cb30459836041ac215d91098c782c1366177304e84d8c6141608e10aec4e8c61a420c790b1a836bc6fa22c3196e08200411660d8106b08c0c62bb220318f058ff4613662fd1867585b0a6fa30801064e835a46da20cb3045987eac1b02165d06b087c6410ea09d916c08342c2f6617ca9b68c7dac7b0217b5063f4ab463d422d809968c3274169608cb19a8832cc1b660d690fd582bac2cba164305614bd4616ca1e6919a887e5276a309b518a84ad461792094899a8c2d2c3e960cb304d987eac3c1626510b6c4a5466f220cea98a8c203442a30a7506bf4f9465e420b4a9728c2a2c2d660b729328c32743dfa2ee09528c325416720939044282d6258a316b30f154d1462e420d809228c5a243ca20d809428c9d843f553051864a87b9417913f9186d58584c6f2309b30bf549e463e860b1d134885d34111a09cd0fe6820b4165231910fe24a6463d461f1298c8c2fe419a121919ec087a4411d63ea10bdc49a46171a0d8d05944aa46192a15e5053c48a461756089c9e48c5c6c2c0d2c9186008325415b616db0aed85c6c11360d9b058d82bec1a4e17410b8982cc42eaa0b449e88c5cc41a412d118459836026a231df1053082b6c2e36085a9888c5a4c7b420c93044987c8c4c23176304694e8463be22a11856d8576c2e360d9b05938349c5cc124118b3585ecc17652811854d87c9c7b412011854e8266c67c20d9b06a38577277c3093105988a40267c31693058d8326c4ac2171b054d85d8c144e1f27046987c8c19252ee18efe859726dc30bf11370c5cc42e813ae198708330a55c30ce304494cb863fe21df105f8821c43c6209489270c31c4129138e186628e4842c2530e1865987daa41c31e7105d6877c25ec321a11ec04dd8615360c7a93b0c32cc3d553b618ef4857a466c315dd042c85d027ac308cb16b0c5b0c1b660aea92b0c2c6c1936171b054d8289c3e4e2e619ed08224a6cc315dd0fd08591c5c421df09930cf68419252261848a8201278c3160d0b864b186193a1e8b0fd585974157a1ebd04fc48186196616b30f5585aac4f430a1d044e4ee867b4209d495d0c2bac3f2a0db304654f686192a16930f9985ccc11a539a19f008251a53432ea10b554c68619620d2090d0cd48417713ea18b5982a2a5d4316b304354da862bd21de916504ea86153609469550c3004153a1ee904f48b2862e8234a18aee8928613360d9b06a34a2862e3616469850c32646c4120a184d982f2a7e43165d1790c32cc3f5537218f0989c863f0a0beb0b5987e2a66430cbb069c48c862e360cba9e90c26e42d863521854585acc11d5392184258a48619661dea9890c788c2cb921218b38877c27c4316471710c5c6c15b536218b2189886158609f90fb5832cc3d1522218b8d8776a78431df11610c7ec4129134218b8d8591c50413821842c8577250430a9d06818580c2bb93fc18400832742bea09f51ee0836f41b0217350b2e4f70611662dc186598d7063ed616c292e0ca704158539c18fb582b0a53830c9d0afa827d41a6a0dbd0b2e4db061b320d389360c5c6c16353ac1864e82bf413fa165c9160c5fc43cda0a929660c7fc4153a0ba50f6b82c3c173e0d5f066f87b7c140609030aee8591c128e171b054d82b6c2fb625418ef882fc418e20d3104a448506160a16c29f20c20042fe2167704bb823dc64012a41864e85974177a1ed904ec8789415d1244196c0827d43e5a0cb49820c5fc415260853062985a226f0317f10f5f8217c2d112b81854e8780c180615dc9ec0c79342d852d8184a687ff43de9258184818280c2bb92981860082b6c19761df1059c828e414061fa1124085d02650317f10ef382c5c2d112c8184ed87a6c3d752481854e82c6c1336171b06cd832ec1a8e0b3904818577276030a9d056d85b6c2e36089b0b2385e6c2bba1fb506904a4062e82310184a48326c7c030a9b0bed4b806153a1693064187a0c10f20dae9900c36042d121eb31600c26cc2be53401840085fc411661ef306c0830fc2d11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2704938b98267ab1ded0ae948f562ed2165c9eeac7a843db12dd584f482ce26bab1f2b0af64975611d616b30455857b263ab09630609487562bf63ed58efd85c6c11361ffb0b938ee8255ab0a930635826cc2be60a1b18b88de0249ab1f6b06598be9251ab171b0afd4c35619620bc8906ac32541b4a0d3105f882f242db6089b051d4cd563c860a150afc4f55618021ddb0bed85c6c15360cbb064d8905242ab1ee90ba04f95615262e558fb5832cc2dda081b05294a9567be2089c992ac250c14a6176b162ac5acc183534558f768c81248ab33e50eed4e1562f2a3df113ca82b0a40ab17f10f798be563dda16889bcac2dc417892795987087bca772b2761044e4ae56153a2aa10aee82ce4464216469acac2a4c16161e8b040d85ce414a61e4304fc4ba561526160d0fe5830ac19660db30fb58586c592b0cc30f218294a492b160d065987f2a512b0b39069c82e6455413f158f6a8224a5e2b0c9b04cd82a6c1b362114958ac7c6c2c5a2315844d85e1a7a2b0b1b064d8266c2e360a9b06cd8289c422b1f2706a382a742d2625611ed087d8c16c60c931e0ac5774582b1f2304694d0563d360926920acc8642e8138158b8d82a6c19760c9b04a382ce46fcb174105f48577277cb16470aee4af9646420b3899f2c5c6c144d23e5844d8589a7bcb0c95044283214125d25e5864a87a942e4a0a7698f2c5fc4152616ed0f768e4126dcb0c9d0b2e8200c10d60be30b598346c2c652ce586008bd9414f217410fdd836642e361e7b06024bd96192a0b1b0f8d85c6c11361fbb04bd829e410aa0a049ab2c5af42c6525658400832742dfa15fd0b2e87eac2cd60cb30bd9835cc176616d10f688230458cb096106c04d19619ca09b89232c5bac540a1ed09432c7fc4192a16a90f6482fc25f4b17f1054987bcc103631710b444ce96192a2bb91f0289094104a1f55062a825547d4a0af690d2c5bac4af13ea58600832543d4a1f25055283694185e0a9f040f82ffc2ffa0ca9055a821b4784a171b058d87cec3cf6292505c0835d43fea1e07044d85cec10f63e85060c821e2524b0c010ba0835643f22080506d785dbc16ca17e50f0c8cb443f293c258fa18581c2d8e2b789212c2bdc18021ff1064a82eb4498a0daf0fc882144638a0aa904a48776c2fb6171b054d8581c19363ec50ba04c716518a2ec51f62c35d471892ec5860087fc42e820b1b064d85c6c15360adb0bed8d31649c21df09262c2ae4468938c5855a87fd2518b0c010ff88581c120e171b0f4d82c6c3bb609db1e1085d02468b1ff1064a8f9145b0a16c90554831441292222106ad4f91618021ff1064a85ad4144217911c2282aa412921ddb0b8d8581c7f09384585f88276c3d3609071fc2c85443fe92f859ee0890126f0b0ce10b9085b42770b08010459836042d86172113024b616156a086d1f428226c2db61e07174287fd27d0b2f050ff84ba1618021ff10ef882fc410c21ec90ba0831441636171b06ad49216141a0bf11442c241c610b1e9b04ed482161b360d069f82cc81411392f0585ad87c1c18a20dc905464ac161aea17409982c7aac17560cb306d987eac15d625789c82c5a2414a61df30bd98786a7c0b2cf913fc4b81658020c6a9b02c23041b0126058b6885bac540b17b304794c8162fe20a930f798206c79b216889202c20043cc20b6106c04c0163d1a0a0d1ffcc7c1c11361e069bfccb0842e8127f9855a87a342e0e1f070b8d8226c16361ddb0b6d8781c15ee1ff1064a821b43fea2af9137cc2aa42d520948957cc30043be20bf1043089b8259f30c950fa182ad43d1a1f07044d8781c3d8e0af70f528369410da2b798f818283266f30ced11bcc20cc14a53d798b38835d43c593579844d85b6a4af33ac10b614e5e610f62979844d82aea62f30a270f89485e6181a367906264b9e62e360a869b3ccf244150d267986b9823cc196617b30fd585bac7b312c79855a87eb4141924798b5a857a411620d20983cc300416720d390af48dee62f32174093dcc34c417e13bb98f888360257730c010b30832a447b20daf1b9c832cc1ae61ed104e8859442e2239990b838321c2e360d9b058d82a1c2cf630b9061085d0417420c4d06bf4c2e642320c94905cc30042bc216e10ba04dce63de61fab181c830bc4ca23d38919cc7cc413e13d398bf8890a43da209d10b888e6642e0e0c870b8d8366c3bb6167b191c8a8e619921688991cc7fc4192a17c906a8825242ede1f0515484a0e65ac20baa981cc30043dc21de10ba082c6c2e361707055a87db4151923d9860082ae456b22cd9061787b843bc21741058d85c6c1ab617071ccc87fc418a20dc9055a82a3279b30c1d05294b366100217f113288d704196608b30f7985b0c2dd617b313acc23cc7cb13b5996e08e96256b308010bf887eac18d6166b0659826cc2f660d730af982ecc7cb31ed104e882244152224509d2cc2004193a08b30fd585b0c19d609b30f058576413b2096906b4836043e32165c9bccc7aac17560cb306d987eac15d63d99932885b0a5b331fbb15484d6665c420bf092ccc787416513999855a87a3253330c010ef882b6c2db609db0aed85c6c11361e9b06cd82c6c3e761e7b0afd85e6c10f61f070f5d8241c1a4e17410fa08b8644a32164d0f268253418fe0dbf0b5a828324a331731148c4e4662daa0c92948cced4444320dbe908cc59e41aaa0c78970cc78141a0a0b0506d7830bc64331ee9059c48866192a2ea90b6a829541aaa296906d78b7a469d20b9511f4830bc144a0d25054f8ab8417fd23e98400883a419292de9840083254193a1ffd0b7e857f4185e165d044287eac2cd6176f065985ecc19520d7305d98f5a269d30ca90400832546ad20c2f1074c22142ede16c30fb585bac196617b30459823cc7ad30d8104a88f4226ad32c3106b48b704756129698400832543e0a0c850bb782564185e0ca9047087ff4735227a904ec857641232166906c0859e41166171117d4c32cc1ae609d093d4c200414161e0b0659826cc1166177306c0825443da1) (ReplayFast.packedGroup 6 0x8f304d985ecc3c1616eb04ec82b0c123209429681cb80c2d661e4b1bd6857643c1609b30bb98a7b25c070b7314f64d80e18ea1ef49301c326c2e813a039ec087dac11d60ceb0575832cc2d6609b306d987f2c3c561e0b0465858343f2a0d6505b28307c3eda35bd0f5187cc4145e15d90b3485ae43e8a170d04fd858d41b360d870be64ebf611ca1f94957ec35847c1932fd8f768dcf245fb08010be082ba259fb094306c085dac2d660ab2947ec32cc61fb0aab050e483f62d6616ab050e4bdf62fb60a9b064d8251c611a3dcd109a48df610020ac104744b5f610021eab05d5832cc1b660bf30fb9878a42da21f211b02499f67c422b809d3ec59a454fb1f310f5187d1419f60afb0b8d8226c163616db105c82fc240fb0c950fe28fb54493937bd8b4f89ef63e621ea31ede4aef6198a0ac5058c82ec27b7b1e7106718e8b26b7b1f310f51882b46d9a308d05f8486f6192a3d4d05528304c183e1deb0bf5832cc13661ef30fa58c1042eca1f949c5ecdeb41b0128bd941e82522617b17f11eb087e541592373d9f788c1024e7b0ac90fca4ecf64baa16c2959ec22e41009333d8b4882742467b0a610ba04f4f615f6357904f84d4f65b9a2b80929ec59c42e81393d867e8a3b2527b15eb0f314c4f67e6a0c9c909ec2d8c16653e3d84a4885d411a5363d8eed88fd42e361eb50b0387a1c188e0a27197a4d0f64f1a26511eb04e0f615360d7a941ec325419c60d1505b887f125fbb0c01064a82a74110a0b39069c82e641b3237e496eec32542c8e2b350b8d87ccc6ae931dd84da85d0243bb1ff10eed87cec2bf60b8704a482dc43f8a0b2d04ba835d412b134dd8ff8832543caa0b15068a8b9d412913f5d860087fc4192a0a9d0b498c674144e16270b8d8226c3bb6177b0afd8591c164e09a7057d825247b420b3305b88234c3f8a0bc504518296418b21e850aee85d0413ca08190b5887d125f3b279d19f28f6324f3b0a9d0f898224c11460aa31ed08acd42e4e15dd044d825d46939319d854e87c4c112608a305518f684566a17270aee8226c12ea0a591a4ec331c11f9249d8bbd857ec3d0a0dc4984ec30043bc21ee10ba04bc7618020adb04ed8c8342e361e9b0f5a82c6c3d760907040682ce41aea0be90ba04847619761ebb0b8d87a6c3bb609db1bf689ee41291221d8bfe8f0761a4a2c1d8b618a5441825241d858d8326c2e360a9b056d85f6c41c237ed8ff889be419293bed905c8266c49da25ec91f6c2ab411393ded8b498349c194e32b492f6c325463da0a9c94f6c324413a131ed858d8266c5d1a25610b8d8366c2e660d6305138351c50693ced905c8266c7a2a24ed86cd8351c570128ed864a82a7462da0aa906388ff343be20aa3045182b6c2bb62b350b8d8366c2bba0b270693881d262db1ff1064a82a7470da0aa3045188fd4566a09490aee85aa41a621f63150882fc270db1ff1064a8ff343daa16a912a64beb6415a308c9bd6c25a416d20ae49dd6c309416ca1f9499d6c32543ce20ce3048a826643f8a15fb0efd85c6c11360cbb0f238f734711926ad865682ff4555b16c314a88204a455b0cbb0f5d8ffd42e361e9b055182c9c124e32609056c2a7416360c9b04cd85c6c15360d9b051387c9c1a8e3da11ee68224c5d1a0c9306b18c0d2425b308d04cd8f4541b360d471ee64e8b6561a09f09516c226c17b5322d857287e52445b1ff1064a8f73459820947055485aa4153617db04a44ff36529a21211a664df36153a0cbb051382ce43e2609e916da4f7364b020a9c96e6c5a4c2c8e09470b8d82a6c144e1f271ed08b33411a536cd854e82b6c529a171b04818280c77c93ccd9e8a8c232599b0b630b894d33618023d1514a68db82519b36c1144a4c3363d220db89066c32541b4a1ea506a785ff42bed3b4d86d287a94117e17fd0f674f536192a16f706d285ffa4a9b0c93122a82522529b0adb0aed85c6c1b360b2706938c9824c9b0b1915264e936480a1ed09526c7f941989324d9abc82bea449b160705138329c101a3da105168224a509b0b9705f08595a409b0d0706cd826ea5f1b2c5104754de3613b615f093c6c5fc4152617a50fd287e52471b33e50f894f636153a164704638577412ea08fc94c6c5c641a321e1490c6c7a8c2e253e8d84c282d125d1b1693058d8326c2e360a9b051387c9c791b08d31ed08c5d2691b08e31008492366e1a0aba9c46c3254110a200c9846c300413c20ae10ba04bc362c4e370d844d82bea4e1b2d8105564ec361a460a449586c2b6c2bb6171b06cd82c9c1a4e250d9ed085c4a721b08010aec85b6411423e0d8fb0836025c1b0c010ff887f44106215f10bcb4c836153a0adb04ed85c6c3d3616470f5d8577417320d389006c26641a713ff5854e832ec58ea171b0fb18ef9257eb177d0aee4cfd613220db891fac2a743bb617db041d85c6c15360d9b05138251c194e3074977ac32742cba08030fd5832cc1ad532f5840683254163a0aa3064987c4c3e66082d0ff68bdd241eb3775054e4fdd6166608d297bac2a8c3d993775865d826ec2e360d9b0b238341c2bba1eb504064d5d61146257585138324a72eb0b391cbc87ee262eb08a30649485d6194e0d9b041d4b9d62d261ddb041d85c6c1b360a2706538d0d416252c75865d8df543d7524758538877c270eb1e7f0bfe82f3a60eb15dd103acf68440693fb584f685a225f6b3ac11328878ba4f6b171b05c34eed61b0609e9059c8e5e410f13db58fb58330a5b6b1f630aee4d6d612ea15dc92dacd054120d39b5854e85a4c2c0e09070b8d87a6c2c8e0b27049385774656b08d31ed08358c11252cb58fc883484159a098c9c5ac2a742bba2b95121a8591a7e6b15fd0b7e859726e6b2651120889012766b2b0504064acd62d26164704a385c6c15360a270f938f684526b08d305b18224a426b0a9d0eed85f6c7aaa171b054d832ec128e0b39069c827a47041343584518234a486b171b06cc8cc82506b0c93181ac2a8c2bb920358fb18224a7fab1f1504694bf562fba165c9beac5c6c3d36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x335b85938589c4a193d5b854982e4c3fa60a330b0a82854102a089d040085fc4193a285b0b2e87a64147a0c3d058085c043d422d8106098d86a50b708010bf887c6447363b9a97cdc77c465c20a710ba04ee6e16a21ed095cdc20042fe2239b8408827427b3708010bf88327415262deb0fd28f06c2d861f6b067582bac5c560cb304d9836cc1b3a08b30f798252c13d61e0b05e585cac2fd60bab0aec8276445821f69051e830f41b020919058c87a845b023a1b0fe9828cc2c2a0c13044e8d86e2d120aed05564e86e79161e1506768fa2c54a53c1b8400822042d8617f10fb5833ac2dd60cb304d985ecc3ce61e0b0479827643da20c29047c82d425bd70801064e82a4c5b1617930fc987a4c6d962b6b1ec087dac11d60ceb0575832cc2d6609b306d9878ac3c1608cb0aec87e54135216b91d2c877542faa170c95b5c2004193a2aab0aea8775417aa0a5d040b85e7c147e093f059f834041102099d10188576413b216c30fb5823ac19d60aeb0b75832cc2d6609b306d985ecc1816080b05e585fac119608f305748b6043f2a15df0bb282e1468021ed11df683544117e1e9906318304a5557242b1f254caae100217f1064e826a42cba1fab0435831ac2cd61eed065985acc136617b305058592c169617f30af982ecc13b21f950b448deb41b020ca10b50878a25c570801064e87dac19d60cb304d987eac3c16165d04d485762485717f1064e85b0c3ed608eb067582bac196616b304d9836cc3f961e4b0f158782c1196160d0aec87e54147a17690b868232415c936cb8bf8832744c963e4b06ce85b0c3ed608eb067582bac196616b304d9836cc74b21e4b0f058232c2bb21f950bb482b2415c93d4b860982ab25a971f4d0af64d52e15b616db0b8d8226c3bb60a3b15a84f92e10020c9d1d858e22a4c9708010bf8834042d8608eb067582bac2dd616b304d9836cc2f6616730f058232c11e615d90fca82744119216b906c84f62e1b2209d096c5cba2c152616c30575836cc1196218b8b6987e527d1731d505564ba2e1526308b19458243c171e2f0a9945c8b045b823c8b854987eac1036343d05294e22e193a3f211ae04c22e15260d9f061f8bc2e14a635c11385c32cc10353b0b84d48c0c256170a9311608b8a42d86343d172a4d42e2dda0a529285c32741526085d062e87b0c13860dc305e18214c18a61697056f85cfc2dfe1dff0f4e82e7413260b931e598cecc2ffe373d185e82a5449e616b30b8582a2c15da1eed0bf88efb4177e1f4906648d3cc4de635731098827624de715d90f5c8782c3e7209b30bbc833ac158534f39c798c0c249e7176b1dd94e3ce1002080b0fc58211445fa0ae90b61828043ed60ceb0659826cc3d960bcb1b014d5ce100209690f348307c3d461f3116398eecc2d660ab306c082c642d3e3dbd1e39c79c46ea52c73840082dac2ed60cb30b5982b2c13960ab3065a87bd43d420d809dd9c582c11d6334299d9c5fc418261deb0bf587fac196609b306d987bcc16d61f4b06758242c60820ac304ec8250c19f2273c9e59c20042fe217c904048d8cc2ffe0c130ef582fac2fd61feb065985acc13660db3045982dac3c961f4b06758242c158615d904ec8250c182a34c29b19c5fc479da0bbf1d6987cb4767a2bd31961833c46ea6169f1fe1832cc10960b6b16f18d58c12861fc915614af4e152a1fe5060a85a7c3ce2375313de8307c5da616b30bb5823ac64c52ed3840082bcc3f162d429d69c20043e9a2a5310a98d70419661ecb0af6822ac2d66160b06e5827646d8609f49ba9c32543daa16551bf68776c17b617db0b8d8226c15360a270efd87dec6325215399618ff0c196608b3042587b2c44a52a538bf88a30c4d2522538400832543daa16551bf6833c43bb60bdb0bed85c6c11360a9b0513877ec3ef631930b4f899341b020c7514f6827d44142177298c9c338c178a17130f5187a126d27097d0aee49a4e2c52089c9d49c8c8c51da0cfd1b718f734145e1f4d0ff88d78c15b6171b0eed824ec164e35c1065985bcc3de6084b05b582dfc6426304106a48252418e23b630f0e8f28c1652169f04688aef42fca1f6e9909c5fc43fe217c90404825241a6237e30b4f87f946ac6094312ea82b0a6fc70c950b498f28c7b7a0b151a1a48f8e192a09151e514b78e3fca0ac49af1c30043fe20bf10ef885cc41a620c710b388a4026dc70c010ff88591c128e0d470b8d82a6c1b360adb0bed8266c17e21df10638859c45ec72da304a44dd8e3f62175105944ed8e192a0be50b8a834543ede169f1ab1c786419892563860087fc4153a25ed191182fc43be21731069885d043f623d229931c250c1585226386008ef843fe12c63854e82b6c2bb6171b06cd8591c164e0d271ed08224c62223ba384718577257470bf10ef8859c46d462da38f1885d026b471ef31030827ca73471e190ffe8276263471e7106718e8427d47090706064ba8e2d4615dc9b51c30043fe20c710b38825245e4617409e51c79c419c627bd0ef882b6c2e36177b0afd8fc8e3d0a0bc49791c776c107623f50b8d8366c1b6a224c9191ce4f47b853d2384a48776c2fb6083b0b8d82a6c1b360a2704a38329c6c473da1064982a8c114620229911c2a7415b615db14a685c6c1b360aa304518591c40473ded0aee4ff0e10020d730fb58a7b43da20d510f288b3f419853dc38f768cbf42fe217c9196183054185226c30659835cc3da136c38f50831d24d870b6b04a18ab0e48ca0ac29961ce80c58860bae9e61c58a4128634c38fca82464717938c386508360251871eab06d582eac196609b306d982dac3c160aeb19a1c276415860cf904a14b50e3f0a084505e0858c272870a9d069882fc415b615db1b6685c6c1b360aa304518591c2bba3dcd1ef64b10e18021ff1064a82a743eda32830517882b4190a2f7d1846825242bca0d31106a82fc417220adb04ed8db342e82171b0f4d82a8c2c8e1ebb0aee8f73410b20d389941cf20c45073d610fca4f20e5b820801045982dac5a060d810f288e9342ee6) (ReplayFast.packedGroup 6 0x3c4f17068598417c2224f9a478795a789f0adb0b8d8591c5042284e9c27cc13c509f280f0f2b4c13e153a0be1170682b6c13b6171b0f4d82e1c2c8e1ebb059c834e413d215dd0bbe87df41a59318f8692824943cae1f5705f085ba45c1a2a8f992683512651f1f570f5182d145e1a0c929a47c90a4491f3ca70b614e23e2c420a509447c2c3c111e1e8f0fc788c3c4ca20c6b04d98f7dc2be63df09187ca03c7de23df09687c2004193a1f6b0675832cc136608b30fd58782c1796310704ec8a51c2cba1f19043e83604126a2d809207c5b0c5f1a170c9407c5b0c3ed60cb3040085fc411661ef31202890a467ef09d1117b87b427bef265116fbc7eac18d6166b1cfbc32cc136617b306b9857cc176636f7840085fc46e6a3a4d04e888bde53da169112284b3de18020c95064e82a741a1a09ad150b833f43ffa17fd0efe87bf4686e28770fd4831a414ae088f0b2e87eac2cd635d7065985ecc2e520b55056a8dfb41ae60bb30eed890142e3609d10fdd85c443f712877860085fc43fe20c95064e882dc3fa208310f6b82f5c1a6e09b71b6b859741b4a32230b9487eac10d60c6b0af8832cc2d6609b30b30835cc16961f2b0bb5857cc14361ed1161b8845c2d1120b7989b897ec156a35d71bf68776c2fb61f7f0b8d82a6c17361607064d8251c526f20b91b134c4de7c6e37ed1aeb4f8de3bb617db041d85c6c15360d9b05138251c194e3916961bc35446df53437854e85a4c2dba0c83054185a0c3d061f370baf824fc11fe095d0bae88f5e1b7e3dd799d282d341afd35d79b6b8935a4baf08bf17da87eac6e6a2fa890ebc27447daf1fab0659835ca6daf0c010ff88325412821fd10418826dc1b4a322304f84935e193a0a9306548865c44ae085f0aef87afc2cba1fab0435831ac196616b304d98de6416960d2b0f9585aac14360aad044e8f6d4422e15ed041988c1c431522578bf88e65c13fe08bf17da87b7c6e6a37990fd5831ac196609b306b982d2c1a5615f3050d87b44155a089d108b887ea732f0c9506d28f3b451d921978bf88327415260b0f044787e3c2cba1fab0635832cc13660b4b069587cac3d5615f3050d82ab4113a21170af68ec5e2d1216d30b1487e52462f3a17170b4f45e193a15df1bc08b8142cb93917864a82a741b4a3622908bcf6d413da39c6970bc32541b4a2562930bc2e0c14f13a17957383252542f1ff1064e88b046b8e0ab51dbd8aa9c17ae088f049f85e74195238e70b30882e416361f1b064d85c6c11360a9b061d834ec2fb637ed1214827443da217110b288919c65ce09489573c369477d932e7864a831c43fbe3d9b0f0e83154165138e798338859c6fda1ddb0bed85c6c15360b9b0b038326c128e346691b3c2a745702080d06498224c15460b7d0aee4c59e1a622c2090b3cdb8c6bc60adb0b6d8276c2e36089b0f4d82c6c2f3609071a33cd89c3fbd2467864a857941a6226a69833c325440cf1f2505528347c13de27a7854985b0c3ed60aeb0659836cc103608cb18d387a4c102a202698d3c2a4c14a61f650fca87f945f4926a785f682f22754f1f3d0bd14aa9e195220a69953c7874129122a7846882ca2794f1f6b0675832cc136608b31d234a29e570232229853c7db4139920a796e08ac9a7e4f169305938269c7ee927278fc885d02764f22211bf64ac9e11661ef31202890a4749a09d1040085fc4199216890f2883604138230309b13c3004153a0b4d0ffa828342cea1e750aee85d04167a1f911e884a09e14ea302785a687fd2404f17f10575897541b6608cb139e4ef1e2fe21f4b06558f3ea478f0ac90af64f71e7ac2278c96e3c32cc791535c7956389b1c5f0939c785498294c2fe20a93061987e54159235d49363c23842bbd3ac78f8a82cca558f0801064e8e31c3baa0bd50aef8931e6ff62d809c63c90a42d861f6b0675832cc136608b30f798782c2bb209d918ed87ca41152378114238b8ac528f1f6b0675832cc136608b30f0582f2c530d3a478f058a91e2bb231db04ec4891e193a3df11c2a87bcc177a337a9c23c9c2c14a528478400832743ed60ceb0659826cc11661ef30f0582f2c6f02390d04ec821f43e32290716c04a61e721a09d90400832743ed20a3d156883602750f0a931543c7a4c510d32879df68a3b4790f2b811643c251c6dc60a9b0bed8dfb2510f17f1054985b4c2d860aeb126a836cc11960bab134987e52460f39710bf84f41e49aa16c29683c5c6c3d0d35078afa827d43d4229078be083602620f2afd04004841e2fe20a9305298c81410660a3305648ae841585220796e08f01e10362c0785498227467f627fb05294a01e10020c9d0eea82f542dea37fb9fe882f2a4ff70ad317e88de443c2533fb8549820cc2fa60ac314a88584a4bf71ffd0bfe87efa53f70a2506928267a43f70a290b444fbee6bc628850ffa4dbee2fe20a931eda8250c3d260c331e7dc9cf42bd92cfb854987eac10d60cb30b598f6d42ed6083304a14bdee2bda0cb30f9549dee75422b809dbdcf5841952278c99bdc32cc141609d89ebdc2a742d261f430be187f0c1aba317b844187c4a42f70a750ffa4f9ee19662e7b8459890126cf70c010ef88208413e12a7b8638827c264f70b4d0506489ee2e361fba9e3dc300477da256315c08591c1a8e171b06cd82b6c133636e09bddc936c2d1127bb860a8250a77770c9d11c482a4a67770801064e87dac11d60ceb057585bac196616b304d9836cc2f6608b30f3987bcc18160d8b04a587eac13d6081b0b398202c3c160bcb0b9585fac175608f30aec82764458209a91ead8ae6c100217f105498eb6c43b62a3b0f008302412120a5314c68ed6c5c552a3b84008327415260a531d2c8be9413da0ad30676830543fca168517698f76c2d3a0a3d0f4c87a843dea3a1a9eedc32742cba22fd043e87ef43dea3d4a98edcbb6c100121db8400822dc5db709d10f688270471853adb8bf8822742c52298d1c6d822dc608224db86648274271b708010bf882a4c5f4a1e0106048b8ac14a63b5b86b485bb47b15)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8310618828c43f120849062487cdc2d6e1f81062087a245072089d0fb68207480c209ad0bcb501862f2e67a129008355adf430a9d14a69de86194616a3101159e86192a63a104f8976848d4236d70b72824943ead63a1864a82d5415aa5820aed0c2a7415b616db0b8d8226c170e164704c383734127a15dd0b3e824b2a343081b1083586861b7a09f4a0d0c2a4c10363595050a8294a9d4316e906a25da8643aa0c94ab50c32cc3de61688a350d48041aae6e21399098a84136e0c6d0bcb58a86192a0a9d0692824942c4a1e570fab8335c190a16e906a2833ec15f616fb0b8d8226c15360dbb0b2382aec2eb60c7b0b1c87e64133215dd065c87ee410f20d8305285cc86192a1797229082b54190a09f10f2b83494144a09b716318335a8a4358211b6b827c41a4a09250b6d8795c3eae089b0b7482bec1a896e21a1e09cf04b8427020ab10c2734156a0a36a310c7a1c130e171b044d82c9c2c4e52219ed09888611260c93055189d7ab8430c950bcb8893c190a4fc12c10820dc195a36d6ac10c32543daa165527405c086192a395f041b9df046f321e57064293f06609e1796bbe0c3254440e17971b6b87b5415aa322eb5e0c35cc97830a290f685cf062e5a395f0b56820da87836b41041b947042e5a70c10f5582eac19660db30fd582bac4af217970536826daa38348c10456826dc2f2e224f064a82a74190a0be1170689a7c15b615db14a687cf42e360d9b1ffa8591c164e0d27069c857747b42177d0449593063c6e0b4d04ed829d43d363ea2a460ca0e4e18317f105498227419da0aed1902832cc1ae61f6b0f6882b0c145208331ad185a22d6831f2d3ca08227411da0ced05768c81419660a7306b98272c13a215f5059a83642f2831eab06d582eac196609b306d987eac17960aeb12e0579063e7a2bf4b720c2a4c66f2089cbb20c7dac15d60cb306d9833b4b4830aed3520c2eac7e094a41bbc0826dc1a4a09250b128795c3eae0cd720208b83415b616db04ed85c6c11361e9b0afd8591c15f609c73c40501062fb21fd904e28e8fc1a894f818b8d833eaef033b3f0f2b87894144a1f57066b916045c1a55810bf08ae042c8e1e470b8d8226c19f61dfb28c0556062cb659810f2d5160615b616db2cc0c5c6c113615fb057d94606178a091305a2506062cc208e11706899f4106d4e818fa68a3fc1aae52010b308b83415b616db04ed85c6c11361e9b0afd8591c15f61ebb04e39b404ae02788114538b2faf1031f4304db83494124a16250f2b87d5c19ae282106a2877a4138a1f990b8155c06153a32231417826dc3cae09250b1289a7c1a721f57066b877a43f3215dcb680d1804136e33050b6187dac196608b30fe58f01c480a0cad0f2b820dc50423fcf0b1a82ad4146e1e912b00c5834481d6601855a8c9ea8c0364010f2b9400464462e0d3900c5984a40316c33100c20042fe21f6b0b75832cc2f6608b30f7989d62c8033b590b30823845c1a0837056d8a284514d50019ee68591c3c8e171b044d82b6c19f61dfb1706859842fb21fd904e28351419ae1f5705b285b0c2fe21f6b057585bac19660db30bd987bcc119608f30fca827443fca38ff854885a2251ff16931917820dc487e263f051b88efc50be34cf04db8795c7b9a16470f238251c2e36089b054d82b6c3f76097b05dd87c9c5c1a16610bec87f642d8616eb0bd9823cc3da209d10b2885c443c6e1e790fdc82e0c197208d319dfc5d0c2c0923bf965f826dc1a4a09250b128795c3eae0cd70b748351419f60afb0b8d8226c2bf616db04e285f645c192cbf9d9f8795c3c4a1f570f5182d1415f6089b0f2d85b6c2fc22e0c9d9fcf7342c8e1e470b8d8226c15b60cfb0efd8b8342fb21fd904e28351419ae0c250fab498fe547e16c29d1fca35419f52a3f840087dac5a3e0cb30bb0825845a21243f9b0f880fc3cae08e11a47480fe153a2a9f142f826dc61be22ad16ee858e4735e089b0ba38b6bc4ebe15dd044987df4144e27b506964bb7e100208eb067585bac2d6609b30bd985b2c179608f30afa827441b820cb4986fc27a456be171b05138224c4ebf0a9d16ee8b6d256bf0a9d05c38591c2bba1f63069685dd43c6d395f840085b0c3ed60ceb0b75832cc136617b3045982f2c11e615f504fa87b4413a20dc105508360250bf080106568d27c158622070f55832cc1166239f19cfc5d8458c9239f840087eac780e0dab05d5826cc1b660bcb0fb9827d47f820aa10f6849a7e5c1a2c81059c4aa7e146e2b1f04db832b4593f16c31a4fc7dac15d60cb306d982eac780d209f864e82a4c2cba3bbb0fd5820cc77292b1f99118b8342cc23d1f8b618b47e100217f10fb585bac196617b3045987bcc11e633f69b0fca0bc3cae30ef1cf7826dc64462e0d119789abc2e360dbb0afd8591c735e089b05ad821ec15f60a5106a287ee43eae0cb906128335c133209c49cf7c24942c4a1f57066b85ba41a8a0cfb0b7d85c6c15360dbb0afd85d6c18f609c505288266419721fb89877c2a7454de09b70492858943eae0cd70b748351419f61efb0b8d87a6c2bf616470fa382714178a177d0aee8360c176a0ba3045e4a9be153a3223170688cbc4d5e171b0afd8591c735e089b057d85d1c1a8a1f5706128335c138a0bc50bbe857745b5f0d8305da82a8c117939af854e82aec2c4e16391f57c324c1126177d181a49abe153a1693065d833ec144e163906a28324c1126177d0fab8228c154615dd06128251c19ae0a9b0bb187c9c11a5232f854e85ba43bb209e90fab8309419ae09c50afd877ec2e36089b05138791c774608929917ccd3c146e0ab513678ff3c3cae2cf71417c34943c4a328f04db4ff3e153a0be1170682b6c2db609db0b8d8226c3d36164704c387aec120e0bcd059c834e4101a1f3d0fbe857724d9f24cf1a678795c50420be10b238b8845c1934cf8bac8b3da499f318f04db8ae04160616470f2b85c6c3c4a1e870fab87a8c1799334f9c278993c631e09b715c082c0c2c8e1e570b8d8789419f61f570f5182d124c9f) (ReplayFast.packedGroup 6 0x89305518f68447ea15dd0b938252412ea089b05b885e1c1659604984df857fc1606082eafc4c300417b217993bc4c7d142d621740b3c4c2a7415ba16dd044b95622d7130bcb0afa52e263fe21ddb049d82ca4129143898ff8832543bb615fb04a4834543f8955898f9b9ba42cb130c9d066182af42d855989947e87daad3130a91047282ee2e3130a93044e827b446f141898549820cc14395e8984d985dcadd1308010bf8899443f560cb306b983534bbe209d1060883324c511528992da87c4ac5136c892144cf454613a20b90bdb5b2262fe21efd132887eac10d60c6b0b35832cc2d6609b30bd9835cc2ed615f305d99ec242d116f098b038241c2e361e9b05938249ca4417b0986a682a4c6dee5df13984cf6d41aa209430f4987d346ba95d09860087fc4192a0ca9297887ff44bf60bbf050b8217c2bbe0dbf054787afc18be0c8f0feb899443f560c6b0b35832cc136617b30539835cc16961f2b0af98286c17660b7706d291fc43c4a0a250ef785c7c8b222c6306a68ad646dee09d11f1b87cc46fda09f104d0821c42e8209490fa0835241b2147f18bf89b7c4fc6253f10fca830a4bbe153f1854985b4c1a9a36f716a5577c61a9a1ed0b6f8c2bb43dda0d4d108b557c63e260b2d22f8c9ed4144d79f18b8e878a2b3e31e4305a85a7c619923400a4f8c7bcc13e60cb30b59835cc3d561f6b0b5587b44113a56f1bf308330acde34bc1044e51bc619867af186a88250ab5e31f950b69857b295e30c9504d2882b2a5e344f106e7828bc159e1fcf06b38595c2bee1ecf04a6901c289e30c9537b88793c15be1dff0b7b82efc3d4a308d05fe8f4542ffd6f71840085fc41a9a4b71064082a0410220a1710eb8c4f296e36d710b3b823dc1b6e097705cb901c416ed6d71864a87a94e2e208570b6b85cdc3fae308d05fe8f4543d6d7171bb3887aa41a1e0c4f06478c23417fa3d1506a75d9c64582707105d282c3c1b3e175f042f8c23417fa313d064d87b7c3f560a9b22c88958419661f270b7782d2c7b42278d06128d2343c3d7071bfd88223c151e40718b7e982c2ff630801184682c6c2e360a273c588577c1b7e0c5f23588f4543f7e3ac104fe82bf43fc608ad0fd5821ac18d6166b065985acc136617b306b982d2c3e56176b050d82ecc3da209d12b588b0dc3ca229ed06c055ac67a2e1691108b51ac6b9626ab11e8a87efad5630a931d6087eace7c22ad50659820cc7b695cb18bf88f4543f7e3ac10fd59cf8419666bc0bc58c2ff42dfa60b10bcf824fc5e2a08beb058c20042fe20a9312b28c4f43f56086b0635859ac196616b304d985ecc1ae61f2b0f5587dac2ed615f305d982744826208090514879441aa2089d06c087cb453da15ed066187a4c12854131951c85fc2fc631dfd0f7e87ff4177e0a17064787f5c7a2d4631854e85a4c3dba09dd0f6185f0c3f860c23054b832dc2d6e164f066f82cfc15fe5cd125e89e0c69fa217bf0ffe82ff42c5e1fff0f898289c2e360b1b184687bda9fa30cf50f7b9fa44417217fd058d88e343ffd6bd185a696d4297a30ca906a687bdc2e0a59d1067a882e4fd220b1b0b8d8289c3e261fff06928d23ab3a317bf2768858bc611a0b1b0b8d8289c3e261fff06568e57a9da30c951a47834943c4a1fff050f87c4c2c4e089b057d948042f5e16e50f9882d12b9a30c95064e8209496a21fff06a687bdc154a1ea5050f858bc160a17fd12148923c7be222470f79857cc196609b30505831ac47aa15d8ada8c29d4d6a30ab50bfa52d46192a0da50f7b54d465a1e16c2b1a8c313418863db4bea8cdfb4e4215d518b4987d4c3e2e089722a855546169a0a750606515462e6e3437063f56546192a7051054e5254618020a9d05139df84124d415186d287a943c5d5e51860087fc4192a1e11068882d9c15ce1767064285ba42dca3974b928c3254153a1ed5056a8dfb43bb617db0b8d82a6c19760a2704a382ce41a7208932f208324ae0a347910f6a8dfb43bb617db041d85c6c15360d9b05138251cb0214791a0888f684d8227a11054e82b6c144e7211064985f6c107616a3065182a6c1b360947101151646193628113608566467b424b10b4c8c26fc17c2082eb8c8c585c17c20b66b0c8c795c17c20836bf48c58bc17c217beb748c2a742d260c83054185a0c3d061f5304ae85d7447ae0c7eb948c3004153a68112b8885b3cf122171b058d8591cd62209270f4d91f82f1230c01065d8289c16720c933588857a4128a0d470af88366c2ce2099b0ba055c466fda23f50eed85a8c2e362574b588d7f8415394b118b498224c19260b6306518234afa2336e31e8a9844415b615db14a685c6c1b360b2706938f68411260b630fb18f052c2232ba3060050446164e1f27065385c6c15360d9b056d8326c10767210bd08c5c6c3bb6164735f09c84618021ff10ef882fc4166209311bfc5b046153a0b1b04cd85c6c1b360a2706a396046ef420c92b408c2a7415b615db0b8d8366c2c8e0d272ff0c224c19261f6317515df862e361e9b0b2391f863d760b391db0834e2d7c315db06cd9be82e7c31fab0635832cc13661eab0af98a952dbc30c9d055e8d592ebc30b250fca55786193a1fdd04dc5178612be66010b2f567862e620d3114625278611ca0a910f5c5478617b61fdb044d87a6c12f617bb159e53b8615b609db0b8d87a6c16361ebb183c56b862f6e0a6d0f1752b8610ce0a6d04cb54b86172e0a6d0f5b50b861aa21e28be70de3842fe15ce18fd5831ac196609b30f558f6d414366e40bc70c7f2410522d7d0f6852386138209d0b870c21b42f6d50e184368319ac1c357612070c5b0cfec31f6b0575832cc1b661eed352055d8615261e931f2a85b0af6c317f1064e82a4c19d60aeb126a826cc1b660ad30bf582eac1026089d04b1828a42c861fbd0efc56586135a0b76b4b0ca0e4dc814961913d879eae2c30c6d0fd682ddac2c317ad06d682ddafcc317f10549820cc14520a1cbb30c5a4c2bf60b27130882f12f4c33aa10f935698618021ff104a0835043fa2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f2d30bc82894e2f370d91e3985a7ac2f30c951d4987b542caa37ed0eed82f6c2fb6171b044d82a6c144e1dfb0fbd901e4a0f20cb305f98212c16d6171d1d9e991e45a3e0ac2b23cc250c57a60d510f148d58c136231930b4f541e61ae60a0b1523501e611660ab3065985acc1ae60a0b0fb585dacbbe209d9056182be412854bb998b38f1eae7737239395c820941a4a1e25051285ffc2dee0c1f0b4f966e42cc24e3929ec566e6f57217ad16318a0e4113a5eb91820883f413e55eb98ff8835247c6e1f312b5ccdfb41292087104f85eae62fe22839044e828a4eb5172b98b7b934e4e67162b9840085fc43bd60beb0bf587fac196616b304d9836cc11660b6b0f2587d2c1b560ceb048582274158615d91e61827629e7317f10bb9836acce73089d239cc28a4bbe17b398f0582f2c2bb26d3904ec5cce6e35208130bff8f5342f5a250b20ec5b4e66a0e0800a69cc5984a2720c6d0bff8304c3bd60cb304598c41c10da0bbea89ccb9ec19661deb040985ffccdb22e16a71cd98e4102617ad0bff598e63bd60cb304598c41c175a0bbea51ccc21441c172398b969bf64104a3d4d064a8304c2dee1deb0bf587c94196609b30b4f8212c16d60ceb05619ff643fca356304a15ff66437a17e504a15bf66e9b253d936ec85bdc192a169325ec85ffcf5b22562a5ecc304c7cf61deaa9ecc34943c4a17ff0b7b96544183d6dd9bf6c907642ffe0c130ef585fac196609b305b585dcc19d65df13d7882b0a83b356d90b7b5fb66192a169319d985ffc8db216f6ab6ccea4ccdb33e371bf651b6675267ad98f6a8dfb43bb6083b0b8d8366c144e0ca73e6cc324c11260b63160a88fd2e9b316610b7b963642ffe0d251285563667c6e37ed12859c3663c4a0a251bde8307a81b30c95051785bdc3d4a635905f08c234177e099b06cd8351c4d5a17ff1ee694d662f5a3d14b1acdf4642e5a7e5934ac8dfb42fb60a9b04a38f734504217ff065682efad2b341590bff832b4177e61599b718a08282b336e31ee65f966d1324e59170b85ffa9cb31ff1064a832b4115a0bbf1af18db8c15b616db04ed85c6c11361e9b058d8776c14761ebb04838bf743ede5e99052a83554190a0baf30cc87dac19d616eb0659826cc2f661ef30bf5823cc18261625049285a7c183e1e710f989566460820d490548825242da2165132e492e22ab331ff10be483544129216d10b8887a4417920bed053f586667b020a7f330082dfabd330c010bf882ce41a7216690b0c9c064183e09250609877ac17d60cb30b598212c15e61f8b0fc283114152a17490b18833143e8237b90b4f5a266192a0ad51bf69c9443bb617db109a85ffc2e360a9b05d7832ec19360947059c834e42cd27019060f82d94124a272106095f466192a47e9230c82b546fda1ddb0bed884d42e360a9b05d7832ec19360947059c834e42cd27019060f82d94cc3267e90bff59866124a3720a30cdc6a49fd17a19856d8a284a4316a199b718f454c2225219854e82b6c13b615db14a685c6c3d360d9b059387aec1a4e3da1059c834e4bc820892b80cc300476c20a9cb00cd654475260c1f06128c68c2d3d4fe9840985ffc2f5a2e16b3f4c5eb4e4a147e98bf8933a49dd245e91bf685f6c153609471ee685ffc102617eb04d985dcc1b5666f0b2f4c28a4113945e9acf48aab42ffd59e99ee68591c128e0d470b8d82a6c1b360adb0bed8266c9cd14ee9b9748204c2ffe3dcd04a382a6c2fb637ed0bd68db8ae5d31deb0659822ccdf520bbf141082eb4590d4ce9b1b485ffc10261deb0bf5832cc13660aab06d589e82e1d30c010ff88a08410da164704a38351c2e360a9b06cd82b6c2fb6099b1bf69ada612921df105f887ec44dc16369864a82c0c7b9a0bbf0b238791c128e0d470b8d8226c15360d9b056d834ec2fb6099b1bf69e1a414aa7a6937d4939a62f5a72112fd48ea4cff520c1ebd34c30043fe208b30f59832cc13661eab0af9822746082081d06a482dfc1292376306368db82f0d368690bd69c842d0d30c1f27d49bea42f5a3a932fd49fea6184a169eafd4cbe6c18016fa999cf820029f5317f1045987acc196609b30bc5857cc60820ac90fa48291418da166905f885cc453016da9858a8234a9b532839044e5d6a648525df0aad4c7aac1b560cb304d987b2c17960c7504fa5c6a67fa217eaa8d4c36643ff161a98ef685f3283530a9d0b4987d0c127a08a30441825f43cfa283d0efd85fec11360d9b0b938211c11a642a9848e82cb2f9530c95054e85a4c3e861ddb05ed85f6c1076171b044d82a6c1b3616c70513877ec3ef60ca71ed085c4c3d46093d045187a14110608d304be82c541b894b29864a82294da515329a0c482b0ac6531e570581826dafa530d97058182d9ada530d1505b88c64aea5369c90ff8554a613d21ee919b0514a62ffa16d8bc94c790c5f4959299e8a8b774de125128b894c2d34d6a15129860087fc4cc02080d1b1e87ad4136a094913af85d043c3a0d712af89a8a611465e48a514df0a42d257229854e85a4c2f861fc30f895f0a62c0e09070b8d87a6c164e09271ed08224c19260b631a1a5a0a653424188a414c30043fe21fd1051895882805333bb10135ff262fe20a932de482274440e0a3305648eb047ca21f94ade4c2a4c3d560dab05d5832cc13660db30fd585fac15d63ac10b0982f4c158565c98f0e82dfa8b930d390fcc85e646fc969c98eed857ec517971c9855187ad4179961c9864a82a7419c634dd2d6487c4c11260aa30b6a857743f320d38ad64c30043fe20c95054e8289c2c4e171b044d8776c2ef615fb057d8252416e2283d05e285e643f321e850ba0857743d4649510b58820641aaa1f44a7a4d292443ba17f925c459d2615260a53040d8286c196609b30fb5831ac7b3163498466834b286931ff1064a82c6c3e360c9b0b4d85c6c11360a9b0f4d8289c3bf617db047d8224c12921e850f2a8de52bc930a9d055189d7c2bba09751ef6820341b3608cd0423858b294931ff1054e8338c7eba21dd0b8d8289c3e26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x516523ea820941b4a22c10b3b9cd928fab65150f569a154fbaa166d0fc782d7c2c7e0aff2f0a5f756cbaa0ba5058782e7c1abe0cdf2572597563fe20c95054e85a4ce6ca1e2505129a3541ada0b6d0427878fc19fe1eff0ff78327c19c61e71049682e1c2f0e08470b8d8226c1b360adb05138791c2ff623390f6a859542e266b110fe285a8c6d2568d5860082a743e86755505a0821a414d2170f05278253c16ba0cdd05078783cc0aa0ce30f3885f142bf61dfb0b8d8226c2d8e0a270b938220cb32175558ff8832542d2666552c8a859943cca1eef048f9031419c61e710afd85c6c15b60a27119c87b5443196655854e85a4c3dba17c30fe182d4c3d2e1f5d050f87a7cc0aa6ac50f3888ce413b615db0f4d8366c138e0d271ebd5a15619ee1e7705db87bdcb22960558ff8832542d266d950b36835b416da171704278357c19fe1eff39b282894193e0ce30f38824b4170e53150bc35b656153a16932b4a827742f861fc304118308c16a61e97066f82bfcd58a73650f1282894143e1e9f0f3893b12ad2b0c01054e9225410d20a6904b382c3c2e1e1f8f05279cd943c4a0a2505078783c19c61e710be2877ec11360bdb1bf689ef2912b1ff1064a85a4cbc2a0ba50b328799417ce0b5f0faf9cd94144a091f0671879c4818a15fb0efd94c562e36089b056d8289c3e361e47105c8ae047e2a1df0b28ac7b5c1a6e5a6139b256456bc2a0b9f0b1f834fce6ca1e250512916141aed5e15b5b288b0495ca41e4bb0ac33d440620c010ff883254efca32870f08834443dce0ae70671879c4c88a27bd0f5194804162a0b55056a940942ece0a270b1385c6c113615fb043d87f143f7216190b3487b62efcb0c95054e8225c12ba175d054f8207c3d461f310671879c4ea8a6ac50f72827c454fa0adb0aed859a42e360d9b0f6c857ec1a4e161928f2c5c4c3caa1fc4a0f2c5fc42d861f6b057585bac19660db30bd987bcc175608f3339c85a2295cb1de70baf9c392a5cb78e5105c965445702164704a385c6c15360adb0bed913966fda5fa8bc72c266c49da4590b472c9e345b8e0b4ab872cca1c10be576513c682d2c3e960cb304d9822ccf67157658f12828942dde69850f0f56d96d05229c0b5b2c8b042cee6364b9b2cde64b2ca089cb1b2cde64113a16c30bf887dac2dd60cb30bd987bcc11e67965a39c85a22b2cb0a931d4399d24860a3204a8b2c5fc4101216090f0483524b60a08250f1282894b4c21ead312297f1414ee0c7705db82bdc3cee1ef706bb833dc18ce6464a632c591c164e2b8119305919618021ff1064a82a7419c61ea3371292c94dd4a6da50b8d8776c12761f3b050382e1cea5260a504a482e041a2a0b71381282cb416521f7d047a8234412b16da58ff88325419f60a270b8987c4c3caa17550b6a9f2a4ed421f4504a4859a4507a16190f6c5ba9618021ff1064a85ac4c14a171b051385c4c3e261e550baa85b547b427ca93b5085c9c3e4e0949044d82a6c16e2283d069d8326c2e8217a10594820749b5160a5860087fc4192a0b1b0eed824ecea52174104a4835c42f420d15381282ca2964b0c010ff8832543daa0b550b898289c2c4e171b044d82c6c3bb60b873a9482bec1292161905b8834a43db20b2d0b3483184ef116e25860087fc4192a502505138589c2e36089b058d8776c170e16473a9482bec12922b810b0c8345416e21ed90b349c094165a4f4906ba82d54ef1170258f0e87ddaa04b0c950b8987c4c3e66353cafe2c7fc42d267dc504b6835b416da0c9f0ff78338c3ce2092d0f5187cc4170e2d0706e65f716153a16933e6287b7413ba17c30fe18208c18460b530f4b8287c3d3e6ac53f62587162db641c5844d8261afd8b57450f3885efc9d8b1f3104f882b6c5922171b06ba82e1c1a596ac5864a87b546fda24550b8958b1679da3c872ca85f3163fe2169338c297d1414ca16650f328247cf18b1eef0f5187cc4168a0cfb0b8d857ec818b0ce30f3882f12be8b4b452ba2991143ba63d06aba2c327413da16c3126a98a142d3a6484a5a2c2a7415ba089704ae85d74153e081f0f5187cc4ea8b1ff1064a87d0c19c61e711ba9827c415b609db0aed85c6c3d360d9b0eed85dec2bf6438904e38349c129216190f8992ca43db208830baa8e9f2c48b0a0b0f05832cc1366081b06d5833aca88b7189056159116a4020c010ff8832542d2645853ac2878441a221ee7057385d9c19c61ea313de85b943daa0ad50b898289c2c4e171b044d82c9c10f608d3053c82e0c2d862d1f0f0b5d616650e1def34c285c7a8b0b0c17058f857bcd30b1e711ba989ef2e30b0c010ff882a743f520a6904b385c3c3c1e0a0f0f5187cc42e8a0cfb057d9aa162e36089b0eed85b6cad7162858bf89dc1414860ac30b7585ecc199208f304e85921610020c9d0b6187dac19d60cb304d987b2c3c160bcb0afa827d4147a3dd5063a5dc16193a209f0b2e82b0c61c21faaad82c2a4c6f32089d04f694684ce9243058659820cc73815d05864e82a4c10ba0c5d0f618270c1b860bc304298314c2d2e08b7055b8793c15be173f0b7f877fc3d3a0b9d04c982e4c81b2175939dc8be14840a3c1d0bff85eb42ded4205a77c95014104a7405160e85ffae80b1de31ea655016ddf217ff297c9a0142ded580590f885fc2d00b1f4d3f7c8dfb42fb60a9b04a38ae04177e5ef90b4f927e4608243f9065985bcc10960b6b15de82a54677617e5193150fe610020d73050587dac13a215d904ec8e68c158609c10b488b1cc128549f98f79857cc196609b30f59941e2fdf3250b1d4957be619c67ca8b77cc349467654ef98bf88202481f26af90bff83494c5720c12b57cc778c7a9a7cf9297cc2894e2f216f6a17cc2b6c13e17cf98b7b93ce413661eb33d9c82efc5702094706a382a6c1b3617db04cd8dfb441723a92a07cdbde42ded7f79854a8ceec2d856f79a1bc85ffc1a4a0c130ef585fac3fd60cb304d9836cc1166177304858a91a86f30c9506d2915e44a160a25386c85a7c19e23752a2bccf21c177e) (ReplayFast.packedGroup 6 0xcb30b59826cc2f661ecb0b398782c179608f32ef8827443ca20d9106e0827043dea1ed9043e831d2d63b17f11dac8fbc42d12791d0fa697472fa3b0a43056157476e43a3b3cb68ec2c6c10b617410b3882982ca3b0a430431858caf23b0c9d0b8e9c874ce92161512159787415860a4325f657876193a1f6b06758b8ac196609b305218246c3c1616330fde82762e43b7c1d05495487694527128b10ec32541b4a3cecbe0ec5b4cfef22282b60ed28a410194c1d8bae8f75c18fd541d854e8db8c57023d15308882b6c13b615db14a685c6c3d360d9b05938241c1a4e3da104068224c2e7a2db4bdf6c8c542e4d5bed86008a4043fe14bed8b2e8caac42e21faab1f6c300416360b870ba0859c41a594ded8456827daebdb09b50658820342f9a09cd045187f34bc9149ed854987a4c561551ed8bfb87d34699e288ebf76c325416aa37ed06a293e043bb556ed86a4994d4104a1695069287894144a58ecb976c32542caa0b55252091a82f9db0c950b2a8dfb417b617db044d82a6c3bf61f7b1f91563b6a4024f0d2bb6911b4fcda29fb053b8247c3d3e1ee7057787a8cc0e9576d860087fc4192a094106a087f44186208490f9b85adc3f020c4104db87d5c1aae16e50f5182d1419f60afb0b8d8226c3cb616db0b138b83498ca17e0bf36c7fc42d26446d2d36829942cca1e6504ef9e3143ced5a6d860087fc4153a786d0fea8305c197e15ef06bb87a8c3e6259b50f439aa14130d446daa9a82edaf0db0c95341687bdc15ee0c6704fb87edc18ee1ea30b728338cef594fad85c19dcd2ef5b0c010ff883254153a4b352e9a9dab43daa0ad50b898289c2c4e171b044d82c6c3bb61647057d8252412526c2d21c487d142d621eed0ba085ddc18b21e59065c857741b060878bb56c30043fe20c95054e9a4b4ee5a171b067d8289c2e261f130f2a85b543e663da13e549da845b9a1f2704a48a0f41536097d064d857743fd21e3d0fa2821e42d620cb9062c85d02ee5b0c010ff88325416361ddb0b2382c9cea5209491ed08345416e26c2d0b898589c11360afb0fa285ac42e8217a1381292e22d25b0c010ff89e3948e6a0a270b138249c2e36089b0f4d8776c2c8e0afb04838252457021f77361687d142d621eed0ba085ddc3cea7128b616c3004153a1fe90bf4857742e8209710f2c90e22d05b0c95054e85a4cfb9a17c30fe18308c3d2e0d5d0fae87ffc143e17af356285b943e620b453b4682bec2e36089b0b6d91232fb9b0c952ea690d34e69a161f0fd782ffc1b4616e523a682e8c3e621ff1054e85a4c3ce25acd04f882b6c2e361ddb05c38591c164e62f53a7a56b3618020c95054e82b546fda1ddb05ed85f6c3fb6171b044d82a6c3d360adb0fdd877ec193609470bdd857c42bba09e305e287f143c8a0da1052c85d0419721fc10fdc51d363fe20c950b4983454162a3e3cb9a6c7a8c1146081f3cba50d361b2e1ea30573575361802564d044b85e0410820d97057387cc419c62b0d37268249c3d36095b3b0a879c42fc215f0b726c32542e261ed513de559363fe20c95054e9093419c6161f0fd782ffc2dca1f31390650936192a704d06978207c2c3e2b0d356291234a2ea171b30da8289c2daa1712b826c7fc4192a0a9d0b4996a3415061e8304ae85d7417fe0daf356287cc42dca768d0b8d8776c891a09490b6d8576c1a2a0871044d8366c87120afb0693858643e8a17130b3485fa42daa1ed921ba8282c2ede0cb304f68d652ed1b1f43056d85b1c144e5af518bd56a36192a628d0fd785b943e625ff4b146c3254d58a2b0d224685c6c144e17130baa879c4b1e9448d860087fc4192a0b1b0eed857ecbf520949068a821c43f8a367b31ba53c3618021ff1064a82a742d26096d05b685c5c166e084f0f1f833fc3dfe15ff067b87fbc193e09af0f5185b943e620dcd0f438261c1b0e171b044d8366c163615fb0b238589c13f61f450ff485fa42bba17410471829c43cb251e4b906d1034129237ed04389d5d413e2171b0b6d8591c11360afb300651036153a1ddb0bed85c6c15360cfb04a3980363e8a1fe904f185772bfeb0c01064a82a74f3ea16551bf68776c17b617db0b8d8226c15360cfb0efd8326c128e1f450ff485fa42bba17410538879643f8979f58f3883004153a09f1056d85b6c2e36089b058d8591c87120afb0fa287fa42fd215dd0f2c85d02b5eb1ff104f882fc410e23101105c58bd6153a16930b2382c9c2bba16e304695d3d6871209490aee8234c3efa42a8ac7ac3004192a2b0d3562877c46cf64b750b8d8289c2e261e550b6a8f684ed421f270fe282a6c1b422602a5bac30041636752931bac36842e814375860082c6c3cf61741062c82012eaeb0adb067d827c43d8a0b44bcbad05d4a2ea37ed0bed89dec7c6d5175918b899f48b6941758ff88325419c61e711ba99d1d412920d151e519c9d42e36177b0f429d982e4eb0c95056d85b1c144e367b20d4951d42eaa0892ba3adf2a47c6d547586008325483520d1521a48224c2e8216d506d0881f2c0eb1ff1064a82cbc15de16e50f9890ed42e360adb067d82d14130a1f7b054d85f6c129237ed153d50ed63fe21ddb0bbd825246fda098506388f4f4168945b59d0b891d478f559b5860082a74146a15ef0f9882f32c36b1ff1064a8ac34d58a4cb505138789c2e360a9b0eed85dec2bf60b270603825247b420d15043882754178a16e50f42532d63fe20c950f8985c4cf9521e550baa8f684129276a10f93821c4153609f105e287dec3e621e84bb9ac5a4c7b4233d5046951cd62e261f131ed09e98457014b3586dd85eec2e361e9b05138229c4a195d358fdd821ec2e36089b19ad554d6e30a0b4eb29ac7d342d8617f10564827b43dda4028b89ac2004bc6a0c9cb09ac2004193a76352f1ac26a41b5220310f6c5d8d615267fd511609d0d41b261f930f6f83494d1c9723584288919aa46b1ddb0bed85c6c15360adb064d882e42be174358bf88fbc42d860aeb0b75836cc2f660bab04798227449b679650bf85ff56192a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb057585bac49aa16b306d985ecc2ce60bab0479997a4ae8568238bf882024199209ed2c6196f0cff870d730fb9823cc19660db30bd98206c175616eb2a2256f0e10020a9325e1c5b4413a217212d619570c15860aeb126a836cc2fa62290aae1d67c47a0d65c3865d87aec2e361e9b058d8776c13b644e4a8e1c5a0c3d064c1ca0e1c3004153a0b1b0b238231c2e8215dd141082dd410b208fcad61c5b0c193a1f6b0475833ac196616b304d99fd0c18161eeb0bf590684102616990b4e85c8ab1871e7304b9832cc2d661eab0fb58306ca8897f43840085b4413a2172105a85dd0e158248e0aba1d2d0c10016743861285a128e871f6b0575832cc1b666a40a5a1c5b44c7fa1ed0a9a1c33043d8209d0a1a1cd7041966081b06769950c15d60db32d205950ed2c20ac2a2a1c2b6ceffa7a18aca1c32542d261fb90f3c8275419720b831fea5f90e3eea1740af21c22b4c4856e43a0ac9e8643be20bf1060087fc418e216711e8a8bd8a94873d1530885c90e120e30853e215890e1a4a5cdca121c33f4ba117c43acf082fc2b8870c712df65b10e154639b4a621c3004153a0a0d0606826d43d6a16750f3a8b28290870a933e819ac0c14a5604386008581c120e171b0f4d82c6c13b61df105f887e844dc17b83860082a743f52086906c787a3c3c72204d33005f60e7ff2168caec1c2a4c3d564a8305d55d60e3fe216930532879943e5e4ea10f775a60e152608b30f59832cc13661f6b050d9dc0abd0766830af682274115616b304d559a0e5ef63204a341c3054142a31e517bd8be9295070cb306d98206c15d62c94a141c2f7ccc021fdeae41c35ac3ed608030b615d20e15261ef30ef9832cc2f661f6b0f0d9dc0a91071f790b685c20e1aa216d0a841c2a4c3d560bab0659836cc10360aeb3b81d340c14a557038f218330ace070c01058d8216c46795b038ae98234ad60717f11d6082bf413fa49fd3abe9cf82fa0717f10549827b4762d4d0384828790c1585550386828d192ca070801064e8775417aa16f4b481cea1ca34149038b768d152e20717ed0ae95440e18020c0d0506835d463b95e039026828e2dc071eb519b05380e75821612bb01c5c1493e156038bac82c144ca2595cbd01c29d4a4395a0385829000ad4070801046085b042e1952038bed884d41536094714105700e620e6002b601d3b8487ba6b3d065d89b04e421440396438f732f0070c1535fe5600e2fe23a4d1202828a46f7550038fd6897b2c007094d2001c7ff4f2b97ffd869c9c06416716ffdb9289a8629ffb6fa92ef85dff62e3616471ee659ff62fe247fdb7d48936af7fb6fa9151f8bb7ad7fb0d510afc52ff61802241d317e88382c7fb08c106c850ff6100217f1064e82a0410220c110b2e8fb5c2da145fd8b7c87852f3fb1631047483112d3fb16850622527f6193a0a930b2e831ac13660a1b04f69ff2414a54efda4f885a22edfb08010f79857cc196609b30fd9831ac75820d01044083382c5fb1e7104ed87a6c3d760d39059c85e643f327bbd0ba0513f6152249e1172882742d1fb17f106b987aaccde150fd8bf887eac18d60cb304d9835cc169615f32ef887e5418521688bdbec20042fe20811064b827447dae3ac0b1bec22fc17fa15debebec5fc42dda1eed1ddd9d5f6183a1688aabec35341952278d2cae8f9ec1695697d9410892846139717d854e87d0c3bb60bdb0bed85c6c11360a9b065d85b1c3bf61f7b04a3828e43d0a2821059e837142cfa1702a13edacf4d17a085f04a693af42c3217990fcc8266410de090537de859dc6fda0ca934de85bbccf7a43bd0f6f5bef618020a9d05938e0543e4d67bd9ed0831b4c7797bbd860082a7417d21e210aee8f8842de163bd900898f72877b0cad05fe824944f1a0b4b0fa5832cc1366623d0bf58788c3c2569bd860093b8487ba0cbb0b8d82c6c2e8216770598972f29d7b0d39065d87aec2e361e9b058d8276cb17a0ca90b829b2f42cee1e710f9885bc2b97b1e710b785b2f62dde16772fd4831b43dbe092505fe8f71ab17b37ed0b3b5a2f62cee37ed06a685c14ae7a0b1b0b8d832ec87ba16ef06549d4f2ae7b473d251c87aea8e7b30790b77832a4d8796b3d860082a743bb617db0b8d82a6c19760c9b04a3917241671753d854e9b0f416360c9b04cd85c6c15360d9b065d8289c3e4e0d471c46834e410de16190fcc857743bba623d065982d2c4f1a09250f6f829b46221623d864e87eac58c236210b2e5b0f6193a53dd0f6f824944f1a0b4b0ba58232c196616b306d987eac3f160aeb1d6082b0c175a5fa904ed87a6c3d760b391c46859a410de1f850b218c482a7bb0a6d31eecb18cbf5143dd854e82ce41a7230790ef487e64694155dd840083254110a0c85043785cbc13a25df10448825441b0141dd8b12830942cee1edf0b7782f8414da5950b36ec26b445825adcbd6edc58413ed5adda4609dd746b820cb304f58206c99ba16ad2cb05737615262a873aae53376193a0a930b61823ac19d60aeb0b59826cc1b661eeb05e585fac175615f504fa822748eba3c06bbaec7ab413ed575d843687efacebb0bad2cb051d76124a535d052985f4c1026083d0b9154d7615261e930569832744d5a16250bde8258aeabb0a9311038d704b7923846bcaec5d64b2bb17f10549984d42e5a625d054482e943bce1ed7048782c3c1abe175f066f8364c3f2616773472820941a4a57650f6f58976e26a22c12b769ac741a4a3d1f31ce5d1763dc608d2aa2ecdd842df5645d856d85b6c2e36089b0bbd82bec7d19705d864a85a4c7b7a09f1045182b6c2bb62c630b8d8366c1a26177b0afd82c9c1a4e6da918c95ce763e9a629ca9cec226c3e35639da90097672873b171b061d82f22bb3b17f1354e85a243de609f3065985acc14e60d73050587dac12e60ac30400977c413a20d9105008270416a20af90f6c59a761b0e0d9b04fd5ea761a5e62c50fd75aa763e9a429d0b619b2741559629d855690a767fa2172abe4ec5dc418b21fc4b64ec2004193a1f6b0475833ac2dd6) (ReplayFast.packedGroup 6 0x550305295982e3fca3baca305c215c111e1e4f3505c32a4a4154a0b842a87ee2e417160735e85482e1a9a620b97c29e57284170d4d3e05cbe14b2b95c0b84a692e8ad8171ded0f665302e2fca1e1917a85502e176a2f74b205d002c1925440b864a82a742daa1f552405c224c19261f63181a5802e174635b4a005c228cd8857ff3864a825dc91e670f30f0282b542daa0ca905d685fc4192a36e32979822fc2ffa1ecf04428321414de08af39219fbcc113a41f3065987ecc1ae60ce104e89a3f4ec0638fea0f9d240c85057ef38f55836ac17560cb304d9836cc18e61f73067082744bbe20a9106a88d002a5e70a9d0b499290ca83a0adb0aed8a53412ea171b06cd85774164e0d270f918a4d291e73b4d064a5c3ce19526c73045f85ff43d9e7d7305d693dce97fa7773a1698d78c1aea0975056d8276c5e3a171b0f4d87cec3d760b59069c5f5ce2fe237ed0eed85f6c426a6b3d0b8285c6c153608af068f832ec19360947059c834e45fba70190537827bc2fca3bad05a587d2c11960cb304d9836cc18e61f730670977c413a20d5134f85b1ce192a0a6d3a39d41cc3daa37ed0eed820ec2e360d9b05138329ca2655073854e9f4442d254073864a833d43ffa637d0f6782694db664bb33cd951ecebb661ead16ee8f454b2a54bb38f02824141a0a0a6f04578a334bb671ead11565b6ce2e0a49b2a6d9c5cb412ee45b325788c2328b670c6d28d95e6ce93661ead1476825da936716610f569090aa3677251170b586ce18020a9d290c9b90c17e21df10eed82f6c47ea16710b8d8226c3cba1741065d822ecc5671e21152850ace187a17b8be59c3004b2a61ebb0f4d8276ce16554b386008591c1a8e171b06cd82b6c133670b385f8877c42e62253ca059c2a4c2c2a350aaf99c5fc42d1216c3060a87e5419ca25d4a399c22b4b9b97b33853a9d4cc3fe96b33860082c6c170e3d790ba058cce15b627b50f165f4ce3c4a0a2527865b4ce19660b0aa699c31c43c5975338ff88581c120e171b0f4d8776c13b634c4a499c7f2cac0171338f7695a82a2677cd90b49584ce18020adb04ed85c6c3d360b1b04838ecd2ac676833064a598ce18021ff1064a82c6c3bb6093b05c38209c2e8209490f0e8dd8c165a0895068a8578aa8670c95055287b94551e0bf0ac19d20cc153968338f529856290670b3d069e83482a0671ff10f8d8326c11360a9b069d85f6c4b320948abe9c3004153a1f750bba8b282b7a70c01058d9f90c18021ff1054e82c6c10b61ddb05c38591c2e8209490aee85d443c3a0a610bbe82cb293a716712e215c74e3ea20a60a8e9c5b0c481e24950fb55fb4e153a16932d6985e342c3a3511046985df4c69215d2ad69c5a4c3c5a0b2d046682b8cb60562d385908360285a760d31bf68db8c6bc60adb0b6d8276c2e36089b0f4d82c6c2e761ebb04839654cf6a560d38eed85f6c426a171b054d82cec19761607064d8251cf6a70b39069c82034e0321eb504da82862c6a70a753d2950d4e2c8e09bb2ca95754e192a16930b2982d8c2c3a1f1504498cf947e4d5953860082a741a725529059c5454e192a15e504289214c3f72594305b185874197216550ba182ccaf4a70c95290e9c4a419aa0c5504aa8581c3c0e09070b8d8226c3d36164705938269c2d4e0927242985874ff254853b02985a4ae0a70a7306b995d0ac0a708d3045193eb2ff270a9d05b182ccc16260d43181a55e4e8e8616c2b3c9df4a42c2d4793adc98799cd7455b93840083254193a6e930faa83214d74609a906d48343c2f1e0c4f0b27857dc2db26135047083494144a1e2506db8323c1a9e160f2d318303add2762e306db9084c3bba0a9d0f3b833dc3dee0af70bbb9884c2eb260930b3099b74ba260b77184e9a5f41636099b0b8d8366c2c0e0d470aee87ddc2cea7128b049dcc4cb9ba54a30b1290d0c100217f105499a88c101258c33fe1827b419924bc2b989c325413ee09a50fbb9c44cba2743430bf89a88c101258c33fe1827b419927f4304e89a60cdf517113864a85a4c16ee0b0305a69eb74988616070f038e6d42e36089b0b2982e0c3bca08a3059385a9cee696213a43185eda842754131ae0832cc116617b71202984d2a8271e77064e8a0e4113a4343057b85b0c3ed616eb065985ecc11660b0b0f4587eacd20608f30b9c85974104a1695067b820042fe21ff12bb19a88cf7fa16431850988f42bf20d49066487bdc2eee1f7705bb836042c3208990b2882744169a0a750b5682ad43e820a770b3087fd4a406160704a485c6c16e26702a971c28a4ae8562e3840083274d74609a906d482ea41a1e178f06278593cd4c648e330b15a38e5efa6962a471c5fc4fec61661141c9c3048f457f63bcb18353c96c6097921a195d8e2fe26a2304049630cff866b6386649fd0a96c71ff70b6187dac15d676411a4f832cc1b666a230b4a8206c1756718913105e58e5efa37ed34b1c5eb4dc8549638bf885a241aa25742b0b1c57dcc26a16d90f12828941a4a0c0f0b078353c11c20c8f2d31c29b4a5c96a63864a820943d4a16d90afb5898e3f76087b0b8d8226c2c8e0abb1ee682ce2a8c70bf130e28273288c70c95041283694b9ba0cbea431d84d4480a08b30f59832cc13661eab0fb58286c15866e4138c49a88a8f476a2306649ff0c13a16ba38fa69ce8a97473dc12e015ce8e100217f1064e9a88c10121f490664827b4159258c33fe1827442da217213e919928ca94616c30fb5823ac15d624d5065985acc1b667f4304598302c1b1641a10fc587bac11960a1506c087e5415820c250b4c85a142d3a3b0caa51c2494b9b964a3b6919628c2c4a5cdcac51c20042d861f6b0475832cc2d667f430459906843cd61eeb06c082264164616c10560858f4ee096b23854e85a4c150651c2a991c2fbc2fde70e933005f48e480a69833fa15b48e152668232f1182b0cb3e22fa50529832cc18360c4b05a585acc164a0d4b22fe87e52bc470ceb05758935413660db33fa18292c11960a153af05a88e2fe20a932f4187a4c2d86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9505628359411ae1e7106718dd4ce0ba17310698963d4154608a3066695f4c11a67bed0f165f2eea17608010bf883274102216110b86878d42cba0a433f4587a543e3a1632a85dcf7c4a342089ca05dc2eac1b661f733f455bcee11a61de524295dcee2e0a22c106548f71c593d7b3b85e9826f477756b3b86cc8298296770a93044e82b4c2fa60a52a19dca334409a080cae9dc2eb417c2793b3a9dd970c7119553b840082b0411821eb8bc9dd58cc504239a11bf6524ee18ea16f4b89dc2574d645513b989e8eb043f7d413b84c585aac2ed67e610f7c8250aec770c01054e857543faa0835061a828d43fce1dd70f87834fc3e7e08dd06a685c1498776b9b065f826b419520c9523ed833f42ffa0bfd04e78777c3d4a080d0b038241cdfb7171b0f4d8776c13b667db9bf69b06a8fb764db06869176ca3b637ed0eed85c6c2c0e083f18138777c195a729b35d15d76e3c5a0d2d0499834728bb70c95041287a9488c6473306569a06aa3b75edb06568777cb5b6083eaf6dcb27c2c4a2839058f822743ce2081d3199877c2b5b71ff1181382d343c0e09073a998226c3d361f0704ed82fc450ca09c90b465936e192a17df1ee09306cea36083f0eef85d643d4a585b25ad85c6c3bb66c1b0b6d8226c130e5b5b06988c29ab6b71ff1195397c6a96b717f1056d87a1cd8361df105f88838417b609b10f9882c7c113615ef0b1285e1c184e16ed370d8774c102a0c630af1858b4103a1f6d0f7687b3414460c130ef585fac196609b30f7982fcc1816084b048d87d2c19d616890b6299474b2164d030f2882a62b0b737ed0eed82f6c2e36089b0f4385e1c3eda09cd0f66823c43e620a230696857bc3f460925160e5ae6e192a0da50bd698a6c2e5237ed0eed82f6c10760d4d0b8d8226c1b3616070f4385e1c194e769b354d85f7c7b82751b274d8777cdd370b03040653a6edf523d1ebb4dc33f4101a1ddf20388c4f448226fa8b54dc5a4cfa36083eb94dd4804a5373dc137d458a6e1a9a609b067e820fc2d264e1b0eed82f6c1076171b044d8366c144e178706539886c7919609ba68d85f7cae36083eaf8dc7fc43bb60b87269982522ae371693270d8776c17b6083b0b8d8226c1b361e870bc38329cfa37621b04698228cd8154d1bb28d820faea3709cf120296572ca371693270d8776c1076171b06cd87a1c194e16ed370d8774cf83608d2b70dcbc2c15254e1b8b499b06c15b616db0b8d8226c170e0b2704c39f06c11a6621b8b0e82d8c2c597c1b845187db43d996c1b92a087fc298370cad3e855d06e144a1e25046b89ef42ead781bb8b095d72b037094f28f65a06e86d60d252bf55c06e2fe20d093f45835cc11e60cb30bd982aac2dd65328abf5d1fac48527e8aa3f5c20042fe20c95064e82a4cf81615d10ee885f443f4e08570b6b8775c126e1e01060482424186e1fd705cb82ad42d861f6b0475833ac15d616eb12ea832cc2d6609b306d985ecc3d261e730fd5827ac2ce61f8b0b65879ac2fd608cb047987cd415a616d30609821143f2a1757055287cc4677616613db58597414c608d70b1b879c414ea0b4d291a8dfb47df57b6b864e85a742c7a31d506b485f941b227f42a1b5c7fc4192a0a9d0b4987d0c105e0c2f0f2b858bc2d9e09cf0efb82d9c1ace16570bdb8373c179e0ab53ed5820942c4a092506678233c3ce21f31291a8dfb413e20adb0b6d87b6c2e36089b054d857ec170e16470593828ec130e0b7b06039ceac11a60b150f7194eac3f8a091d0f19825243dca723505f6827542f9a0a8505d1829642bb973ab86d1986a2a7571ee30596829d42f9d7dab854995cac3d2669aaa6d5c7dac15d60cb306d982aac119623070fca5a6ae2fe20c9d054985b0c3ed608eb067582bac2dd60cb30b59826cc1b6617b305858362c13d61673040582a2c2fd608cb047982b4c13da16d317d28304c3f2a0c150ff2830a43e7209630b4295d0c2da2169d1769826e411220ce8a795c5fc4a5c61688ab95c5fc42d861f6b0b758809c4baa0cb30bd98202419921e7304798be94142a7f42a695c5fc4152617fd17da827f415fa1fe30bf18359c3f9e16570fd5821ac18d60a6b0b35832cc2d6609b306d985ecc1ae60cf30ff98322c2f16164b05a5858ac3e560d6b0fb5825cc2fe6176b0af987c2c10560a1b05c582ecc8d960a530b8e9df2c778e15ed050a85854d6c577cb8bf887bb42d12160d205987e546dca27890f9c9772c16ca30cd22e5833a2bb97080105729172c1b0279fd3ce585a128b976a0314f65e72e1b621e510f145a72e10020c0139218d78c101a0adb0b1a826d42e36170d058d83244c5a61740a365c2a4c3d2617f10549827b42da616893165c330c4f761f94be65c7d34c2960cfd0bfe8bed413fa0afd05fe820bc3cae16cf04e7877dc16ce0d670fe78595c3f560c6b39f08373c196609b305a587aac2be60a1b21859210c179e08250b12824942f9e17b738708333c119e1e7135e887cc4120e52350f4d8dfb413b609f0b0a5c2004193a0a9311608b27c2d2a09950b1283494124a0d670b2b9f42cd7463305044e8d70484970cb3058587a2c13d6081b0b61823ac19d616b304d98202c15161eeb0bf59ee2c3d260ad33db08204c3e72096305dc8f4842d3a09c106745ee2e2fe20c9d05498294cbd0617d306648204c85661722aec5c200413fa3ac11630859ac196617b306b987fcc19160bb32aee82ee4137208c106745fa2e100217f10408830442da1768b8bf882a4c10ca0c6530455ea2e16960ccb065985ecc2f563c06a945c2e547be20a133e45ca4843de55c8b860082fc4490a0adb04ed85ad42e361e9b2c45c2c6c120e17410f3a83032a1177ce121705822e84fa0acea045c34948a517f0b84369c90c17e22485060682b6c2e360b1b0b2383004153a09b50f5a85d0416ea15dca185df5f411397d0b8f2698382ba170c011b5082a729a17086d392182fc498863421056d5e42e18da6984ac85c5fc43f2a17650fb285a24640a1e28a085c2a4c3cd24c0b1dd687ce4102a) (ReplayFast.packedGroup 6 0x7657860082a74bb662ddd252b834e4136a6e02a52bc3004153a5db316ee82ce41a726c1d04ba831846fc97457867e82c0c1a06160314109a5f42c8e094706a385c6c15360d9b05cd832ec3f760cfb0b038371c2fb60bbb04cd9805c13ee0ca905cb85ab4cb2e68170bf88fbc46b820cb3040d902cc5f296597bf8b9e25c3f6e68171ee08b70410021ef30b6185bac5a3e17b304799ea5c2da249330b9085b041b017a978400830042fe21ff10b88823241182168906c085f24164209490ba08aa84136a31a0a24bc8f1c2fe17897a9009a05cd12f08011ec087a44a3a61f6b0b609645afe2f0c953b8b83214f62e1fb6bb8bda45cf62e173936998d702f62f5201268b9a05ad62f0c011dc285b443e8216510ba0835d42ee2179905305345e10023d810f48886443ed60ac12c8bc32cc77096917ae0b85ddcc22e41670fdb5845e192a1f430b6182bac1b6608cb0fca824942c4a0c77053b85ba42dca0a3904cc97e2419720da30bc1821e2b82f0ab5141387dda982f168906c085f2416420949123c85d02b02f553b1a285a05e3eee177705a682ad442f56017b3ae9e4ea802f7c8b1ef85ff9e1a6270e8aff3c5fc415260ba50bd287e9418ca1de7056b8243c161e0d9f0baf8237c19be0d4d29b39879c19fa45e734be859dc175a793aa2f3c217cf9ce7ba70f6f85cb42cee2fad11165879eb9ce085f3e7387b7c8dce172d1e8a859dc611a45b2a373dee9c627a1fab0b35832cc2f660d7305d99a99a85cf17ad1e665f39e195a7366ae73c3254cece0ad504428321410de172f06549f99c3f2a41dd0f0f97d9c3dbe167705f090d9abecf0dad1e8a8b18c613a4a430b3b59d9e2cee0be105d690b4c14ea1e5ea5b3c2d0c1009736785fe9ee9aa6cf0c950f52859da86cf0c95056a82214190a086f0b979f99c3f2a09252ec585bbc3cbe1f31268582d3414be41678f488bd82fccf0b4b0ba58232c196616b306d982a2c15d616c32af08b182d4cf0ca937d4957742cee17ad36b88f454ed1672511b71986cae8cf0ca9044e97384cf4e43fd0bf89419c181247fcb833dbea413a150678549857b43d2617f1050e8242414522564bbd3c7ab4135a09f6b3d3c5bb4413e0cc2bdd3c5fc4e28e082506ca82e54132a6da70644902ece036089cb6d3c20042fe269c70ae885c243e121fa7042b85b5c3bae09370b9b832dc3c021701060482e5cd54e0d250512878943d6e08d73c8585d5ad54f1657399385984611a16c304cd87dac11d60ceb0b758366c196616b304d985ecc1a8e1ecb04f585b2c11560bcb0479827d42bea09d1058683274153a0c75065e85a742bba5fc7048194d62e64f0c9d371385b0c11da1f6b0475833ac196616b304d992f1c2dda1ecb0f7582f2c2fd61eb730c382494102617230b4e936eadc4f0c9d2a1385a742d861f6b0475832cc2d6609eb045592f1c15261eb70fa6858942bda1e9305698258c4d5954278b6187dac11d60ceb065985acc136609eb0b65822ac17964bc72fe3c7adc3e9a0cb50af694d742de967c784289c8d43cf21e3b0f4d829ea978f45b306368f734415a164704a385c6c15360adb0bed8dfb46b7a5fa90bab8309411ad69c7aba388b04a53666c72f639071e50727547044e57b1e2fe20a93058487e4cc58e16c2b363c5fc4152652010b0482c241b261f933a6398b1e3ed60aeb0659836cc15560bab13d05d31e193a0ac31ec09fd1c113a1eab06d5832cc13661fab05e5986842cb97f47987e832cc13961f2b2db2857b2ae8f17f1054994a6c507222c1044e90d1ce08e16c3063298802868f17f105499d51c16121f9320bd5d51e5b824946aaa3c3004153a1fd50beb82e7c11ba677aa4a3d240cd74571478bf882a4cee761e6d0bf882a4cbb0e0ba50bd287e9413ce1de7056b87b5c161e0b9f06af85d7c19be0b090fc987b7cdf0e0d05065487e5416960ccb065985ecc2f5630fd044e5c11e193a16c31e90833ac147a09b335c45be1e192a172f0b82859dc1b4a17ad29c382b3ca6a20a5f0fa68b3daa70f0c9506428bdf46fda4986aec3c5c148d0d6d878bd6884b29b0f17430b0e884f2ab0f0cbb0f5d85c6c3d361ddb04ed9b06a930f2fad34715c61e4d827cb2a8c3d054419296187854987dac15d60cb306d98206c17560a530be9822728d0f08010bf883254193a0a93207d87e8cdff608110608828442c2217a70b338579c1a2e1f17054b8580416020a0904cb9f01cb20e7d7b2efd82b0c3ed60aeb0659836cc3d161fab040d82eac2cba0a530bde85f4c66aa166304fa822743ece16e70b3085ca4114a08670bd688f8ab20f0c9d054987a4c2dda6e070561826f42cba480704355b81e193a1f6b0475833ac196616b304d987eac2d960bcb0b2e85ef42dea0ced065a5f01e193a0a930b4e97feca2f60a93380382b0c17a60a53060d9201e2d66293cb803c23ac2d6608ab0af6834d4fef55ffb8f1a8903adff708010bf8933ec2ba21dd10be887e9c10ae16d70eeb824dc2e6e0cb70f5b832a49bf55dfb864e9ecec15254dfb8b618325415261f6b047582bac196616b306d98206c3f1608cb05d592cec172e089d06d285f4c14a6617b0fca8211418da17570f9887a8c561a6ac505f88d6f42cc233bb0b2b533ee91f616c30fb582bac19660db31d4394684452148fb854987ca470aa0bd31e83503ee3e9a497abfbdc7dac19d60cb304d987b2c1796493ab3bdc3004153a0835061a828d4182e1e3f069f87cfc98760d76bebdc3274152609cb05e5832cc13661fab040d833ac2cba7d1d0529525ee1526567b28bdc7a4cfcf5617b8b6982a4a82f759890b615f9ee19524da9054985b4c9b5616c2ab3dc5fc4152616c30fb5823ac15d616eb065985acc1b6617b30f798212c3f56081b048d878ac115608cb05d5823cc14a61dd33bdd9beec1952089d0af682824a3416fbb8bf8830242bd977bb840085fc4f97615d105e885f443f4e08570b6b8775c126e1737065b87adc195255baa6ddc31d43c6a16f4aaddc325415261693044e82e5c103a0a3306d2831b42c6e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f6f2077cf7047de270aeafb7d3f5cf6de28cd04fb97ebc10ed676f8bcc87e6457297b6f865d85c6c163608010600827dc3eee3ac1053a87eac18d6166b0406832cc136617b304da835cc2c56082b05d985d042c1a416f85909172c1b015e6f854e832ec3d76171b0f4d8591c124e15dd055193192d4df0c0114668e2d419760b9905a185c6c7b1a0b1b058382a1c2e821e0d0fa882934185a6702b437c2f84849e706f8fa694abccf5e48af369b97ebe2dda6faf9d60827f43f5627891d7059ebe10021e9122d78eb043f560c6b0659826cc3f660d730b15820ac2da209d10b0685c84d4060ce0a2d7c7dfc155a4b77053a834ac1656080d30d7c32cc2d6616352f57c7f2c3c563c60a757c3004153a6aaf059c834e413d2366115505aabe197620f50b8d98e3aa55f3dc11f789d2bce15e0c9504ab83214d65d74af8f48954bca3a616370b1a829d496ee080ca457cf794d91d70af8b6187dac11d616eb065985acc2f660bf30fe58206c3c5608f30b069172c965d6b2fa29b858da965f08010bf88b47c1b021f210b9085b442d22168920599e7c2aa5f68972900594be10360c1b065985acc1ae61f6b0b5595bc42da1612fa3a79433c2dda0a93201787aac17560cb306d987eac10360aeb1d608294c81ee5c2ea917c2c9c124e08d3045193192b85f782f05f0916ccdb1e35e329bb95c0c19dd782f864a827dc85123d153b2b82214ae060876a017c3254113a1f6d0f769240c19661fb306b9858acc59e77a73f679e73c3eee09f7053a90a247a2a7657360e822142c6a0c91043b8ba542e1979cf864a82f848b666d8f27b99172c110a2e9506775fb3e10025acf05f09b4dc3d2237853367c5fc4ec0668fd0b4456b3e3eee09f7053a9333c164248ceb167ceb0413fa0afd06358b00486154ccf860090a247a2a462116ee964a4a2ae75ed0ba05233e7c820ce1347e5433e509a0b9704369893c758209fd057e87eac19661f6b33d351d3e3dda16ed25a79b13cfa154b4f840083254af261e010b808a134172e664f36c787adc593e16c30b128249419d616eb046b85d5c136617b33601831cc11e60c8506708255c3d2209d0b327ca1348c9f45b305cb5e93e989e0c3714269b13c172e4b772e275893e3d6e424fb9289523c19295c4fb300858dad89f086d05cb5313ebeee468eba27c32ec3d76171b0f4d8591c124e2366b427c30041aea097515508ae5416720d83065d82aec2e36089b058d82c1c2f361f070ba385d04121a2cb5045e54e3edb1e4f72b1c7c2c6c2c8e595316408abe2db1f0c01064a82a7415aa37ed0eed82f6c2fb66b3d306985c6c11360a9b065d822ec1936094717ee834e418c21f7d05ac51a3ede1e6ba30b969e23c17c24b77064a9b23c190a16af2aa887abad91f45370f57884d4d16d548fb7fe8db8c2daa52f2bc47c32542eee1f770fdb83214be1e309d058d9fc3e2e36720aaf87d3f5c806d6f0fa9008f5847de23dc10b30983dc3e9a16ad0400830042fe21ff1360785ddc806e16070f038341c2e36089b06cd82c6c10b61ddb0b2385e6c13762fdd043b85b0c3ed608eb0b75832cc2d6617b30f3982a2c11e659f704928589418ee0a77358b85c4415220891260b5b03e100217f1064a9fbdc2d861f6b047585bac196616b30bd9879cc151608f32cfb824942c4a70773e7b83554e48635e3056d85c6c1636085b2881917dcd62e17110548822442d120d810be482c843eda51b6a2fbc227c169a1f1eacfbd31dcbe6569f78b038341c2e360d9b058d8591ca1ed7ef7a57b8dfb43bb617db0b8d82a6c19761607064d8251c5fba7556a57bc3254e48675570442974eceee57cf7864a82b546fda16a90eed85f6c2e360a9b065d8581c193609473ffe94c8aa1ef09bb17ee583defeee40f7bc0d9eb72feef4777281b57ddec46e0be10fa696adceaee5d3723bbd16cc3cfe1f7f35bbd980496ef16071d939c90aa6ef0adb04ed85c6c3d360b1b0b2387aec5fb975779d6082bf43f56086b0635859ac196616b304d985ecc1ae60c8b05a587cac3ed609730bb5857cc1766675d2d3b5e9de18521f94ad3bcad64df6e7077393bc5fc415264c770b44857b43d260ce53165531de100217f104048239415227f430fca85b4416f25816b83bc24942c4a4537044f85fbccb8643dcb7dbc2004192a0ad506aa94edc11ca0a910b6885c841b020ac10bdc54ede100217f1054985a242f921f6d0af687a4c1986094306a885b442e22089106c082c84a36f0c010ff88d78c15b616db0b8d8226c16361ddb051d85d0461aa0948ad5bd1cdc758209fd057e87eac10d60c6b065985acc13660a7306b982d2c3e56176b0af98286c916d68b79bf693dca916f50b72f9b5c2de83120cc2a85bc27b47b6a21170ff18827abe6f17f10b4493cace0a673e10ff18b0da8e6f5d37064a916cc3efe1faf0f3f83214426a66011bf69c90aba6f0a6d2bae5b4de192a45b30fbf87ebc190a4537853a90b4af26f0801047585bac2d6617b30b3982bcc3f1608f32ba1998dc3ca27a373ba183602cc6f080129a1858c2f46f0a4533a185912d46f161536f0528de100216c106e082742c46f1f4d221b8c2741636171b0b0385ddc3eee16ad35e8510de2d5a7fd70fb5832cc3f563ac1281bc27dca2ae4037bcab85ddaffaf7dd704ca82a54f7ad4fd78b038341c2e360d9b058d90d4af7af177739eb827dca2ae7956b9ebceb0418d609b330bd8ef1afbaf7d571d60827f43f560c6b0659826cc1ae60c8b05a5857cc2eee1f7733008581c3c0e0d070b8d8226c1b360b1b0eed8591c147609bb17ee821dc86ae78d72ca982ce41a721fb70b349c064aa060c77066185de4124a1f94bc6bc5fc43fe20c95056a83554190a1fb7066194d5c2d1217c906a883054129216d10fca82fb42e22092505e482ac418ed535785489220cd311435793c48330afaaf09f7064a9c55c2daa6556baabc35bccc02096eb2abc5ddcb2ae7957b30087ddab2af09070f4d8249cc8157157a8019d95aa2af1607048385c6c3d360b2704938f684c815) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb04106a7822fc197e0bff0fff9d8fb60830cad0647836fc2f7e1ddf78c070107bf02bf813fb082b0b7f03e181054977e062fe20a933a419420c113a1eed19fd91d0c2d120a53056183055fb01c781864a82a4c2d2a09950b12824947a42160f060782fdc190a16e95ec09420c4c42089d0f218294dfb032c55209d6f6063fee0999051c826b4cb85ad819d4397a0c152217f104049ff0cb18649e13fa18322ca1060cb31e036e60615020a17363f8265bd30308010f4087f5cd8fe1eb6f8c0c577ddd01b18194038577ba30308bf3acf87efbc303fe81041982f4c7f22089cff40cc9541525be81840a8318c71c19e81a3c982fdbdd03675d5c8082abc1a9a3ef11eb08f704e402e6818400830042fe20c952900954bc157e16bf2dbfaec042caa0ad51bf685aa43bb60bdb0b8d8226c17360adb0b638316de10217413bbf9274c16421e6f0af883604485216c30f98822443ed608eb0ef798ffc196616b3049285a243ce60a8b263b7c20610021f410b9885ed41b0215f10b90879c42e3e16254380879bdee0217110b689645c1ae5f701854e87d0c1a42583305ec85c0c14fa51e0c380c5f9475fa5f32dd80c20042fe21ff11af182b6c2db6171b044d8776d0002179b051d8261c3f8e1f410b9885ed41b0217215a80825242f9216890548b00036a0316930bc882fb460a2583305e485f343da617a2dc80c3254190a0d4d3ebf96dfcbbfe16bf064a82a743e86ec010b2a82d546fda16a90eed82f6c3fb6171b044d87a6c17360adb0fdd85b1c18b617bb41009274ceefe15f1065c87cc43bde0925164fb08041a1ae20105ec825f410f21e3d0b8178806e2fa27a70b8f7080681de0abec100d7dfc157e3dc11f789c2bcc1c1ec01840082a743e8635e3056d85b6c13b6171b044d87a6c2f361ebb04e38f7047de280010fa087ba42e620d81051c85c8412fa17032c1985c45800324290b686000610020c010ba082c843eea167106c08230487fe0d491bc098ffc3cde0d990fa899c0ac7ff2429384150ffe153a76ff2de9577fe18020a9d0b5f9d9fc157e56ff1af182b6c2db6171b044d85e6c14765f7f391a85d0493a65bd30fba9dbfe3cba6632ab7fc3004192a0b551bf685aa43bb60bdb0fed85c6c11361e9b05cd87eec18b617bb2fbf85d0493a6777f0fba832e448525df104e8859442e220a6105ec87ee2beff1ee90fc885ed47a21777f860085d0493a61f753dbfc3664e3a55b7f858d8326c2e360a9b056d85f6c6fda35e2bebfc59843fb2308d04f082c6c3e360c9b0b8d8226c15360c3b0fdd834ec2fb60bbb1bf685afcacfe7235055f9d9fe5a3e6a1eab3fc7fc4129249d3064a87874a73e0cb91214977c413a216510b889282ca0656c7f84a69f39a98ff1ff13b1f85984dc7e094d3acf85cb4848665bf0f5b827dc611a09e1058d87c6c1936171b044d82a6c19525201131f830ec1a7617db0fd787dfc3cfe37ed266f9c8d419de094924e9956fe3c3a539eb2dfc32a43fe20c95305f8f73410721fd90bec8591c3c8e094706a385c6c11360a9b06cd87eec3ff60aa704bd8369c2fb60bbb0f938266c7b42308d05cb948044c7e1fb70fbb85ddca2a67e3f266f8252410ee171504688cefac17f42e7054e82e5c5bba5201131f87edc3eee1777266f821dcb67f453f059385c9c2e36089b05a38331cca7e15dd13af85dd416860b99047e594fe13d22daea29fc5a4c7b42413f04699f8fc114616a711f28324a827f17432ea95f8fe192a6f3b0b495b8fe3f7e6d8705bb5d8fe19520d4d301f87efcf87e0b76ad1fcdfb4e4a217db1d508f732a47f36e31ee68f454c3657c3f860087fc481ee20ad22d98f7342c8e09470b8d82a6c15b617db1bf68e50cd6d1603fbacf85cb4c1be77df05cb9100c8c9d77df864a9bd7c4c7e729b286f87edc2eee1f77064291ecc7b9a16470f238251c2e36089b054d87fec154e0da70bed87c9c7b424cdf2f6f821dc2caa0b5526c39214abdbf1ff1064a9337c10ee3dc10b6187dac2dd60cb30bd987bcc11e6625f0be4825242bca09d50f8a9214a99bf24291ee0820042fe2706727fe825441aa20d810f88887c2a1bf440322d95837e3d6e09f727af9ca6cdebf0af5203853d7e192a1faf064290e7c19fa1f7f131f879fc84be37ed0b5482f6c2fb6089b054d8316c193616c30fb5823ac2dd60cb30b5985ecc11661ef30b39823cc9ffa70670b289d97c1aa25f9ebb2fc30042fe20cef312f820241b221f410ba09274c3eea6b3ab12fdfe7c2fe1425f8ff88d78c15b616db0b8d8226c3bb6093b051d9c8d4129217c9063887874a73e0cef16e097e7aff3f67fd0b4457e7e100217f1045987bcc2d1216c30b7585ecc11e64ffd3833825447771539f864a85c54454d439f909a8dfb4d83636e338c382b6aeb3f7ba70b7e857f4627a1fab0435859ac196616b30bd9835cc3e561eab0fb585aac17667466bb4fc33d41a9a511eb34fc2a4c9c063ac10f0994a7c14a60bd3046154a7e193a16230b2e826f411855c9f855a85ab4504d4c9f84369addae93f62b30ba05527e18020c95054e857742efa0d39049c832143c420a18b04fc300454a2174129ce822eade3f0c95059d832ec1a720939064282862f63f094717ee56c7e2c0e0d070b8d8366c1636164704dd9fff2fa3f1f95060a8fed2da3f0a9d0b498591c118e0b270aee8234c2cea0d430fcc85b8c11f9511fba2b832a4f49e0d0d309785cb4d0de7fef0b308c274509a2d1f340f9a87e100217f10b618eb043f560c6b0b35832cc136617b306b9857cc17665df114f687bb448a1681f9e8a827da903f09d106b982dcc196616b32f575ffbecdde5fefa8019455c192a0a9d0b4987d0c163a765716ee9102ca20616d506aa83214144e16270f1385c6c11360a9b059382f1c2d4e16870ba6829d4b2526e9b0f5a826d44ebe15dd04219070c1a8608d304519c40acddf68ef05cb827dcb5df08010f48954bc75821fab06358ad64196609b30fd9835cc2c56082b0b68858342e4258efa2e583382d1df0c950fdb83214172e) (ReplayFast.packedGroup 6 0xf110d288c2004192acd41430887a04196ebe113b4f7a44614ce1f974308724463fce1dd743087c446192ae111043387a95dc21e111864ab35050c220cb7288faf8463d4a0b96ef08c7c5c2e6e8610f708c32a5cc227e8b4708c35cc11e60cb30bd987eac4349e611e6a0ae844196e511ec308f35041952ba11840083254193a0d4d4cb0bef84130209a905d487c3c189e164f048087c05dfc2098f06db87a95b022172d25bb9e4ec14ea8441040682fdc2c6a30cd0f4882a2c903e16b3043983383b02316ed5408833f481c1a81185d6a4044135616b305458c335b2c19011844e87bb492060cb30fd983384cd9dbfe1a19d826d43d6a6a6ef7f0c5a3c169a098ee7f0c20343fe20c95054e93dcc6dc635e304ba835d414aad760fdf0ff38557c2e8a10fa6abe8560c1abe1864a85cb531429de15ef0a0f84ed3e1ea50fbb82d342eed83e18bbf82d342cfdbde1854ebc1842d259de1ecf0903bbdbc30c01064a9970c13321e71048a828e4100a1ee906bd85d0415361f51052d82983b3c30cfd057e827f43fc63ac10fd5821ac18d6166b065985acc136617b306b982d2c2c561f6b0bf9857cc10560bb30b06aba8418020c95054e85a4c3d4a8ae1383787f0c1046177f053a96dfc96eeb4a1040662b8610020c0106bf829d4b6fe4b770406826d482de1740fe70c3004192a0a9d0fa185754127e0b3f0fef82d3417beb7610b96825dc14ea793b0f5290b4cdb1e4b7742208db8c6bc65b7f0b6a83554101a0adb0b6d826d43d6a171b044d85d042bba0b87059382f1c2d4ecf618b3887db410867ed2dbb0ebc84c1c1d761856d85b6c3db609db3099857742e36089b054d87a6c2e620be90fad8776c12761f3b0afd8261c2d0e1ebb1d808a9442f221e7113c8825233ac3793b29c77b5861a5a0d9b042373586192a1ea5064a821b4156a4b7705068a084e1d27fe70b2385aa46b31d961c22082fdb32c30801064e87d3538c2098104d4836a417521f0f06278593c3f3a098f7330a398419fa0db7064a87a9410daba60c730f6984aec2c0410412b1e041b6de661864a85cb41b6e793b0f52ae98696ee4c42ed30c32542d1e9261693085cb41b6e793b0f529327ba4c3203142e064986192a08250492836dc181e4c9f0f98afc84e1d19c61ead0aa284192aafa1583085cb53142d861057b87bdca23e08250652897944f4e0c76ec30c3254153a16930f52a0a84a23ef06186419c4eb60c30801064e82a4cd74654a3164f8cc146b82169504ca858948496089cd7d0c33f415fa09fd1d6087eac10d60c6b0b35832cc2d6609b30bd9829cc1ae60c8b05a587cac3d561f6b04b985dac2be60a1b05d9a3684113a48430412a62859b421ef70b3f9327c2efdcda1b7489447b1b431fe37ad0d22dce4ee2b58ead0ea285d142172d4c50903bc19fa0afd04fe8eb043fc61fab0435831ac2cd60cb30b59826cc2f660b4b0b1587dac2fe615f3041582ecc2c1a8ea15750c5bb58d423bbac750c32543d4a82a13437835fc14ea4b77060671a86100217f1064a82bdc3dee511f06528979418ee08150fca9a87c2eca1689060e9e72cd4060d80c150c3004153a16930fe18208c2efe4b77053a96dfc3feab4a184da98fb42e82171b0b3882b6c1a5a35e30bc38a8b46fd998a1bb1d835dbd143df2130706a286192a15d5049f82cfc3fbe09770f52821b496ee4c4338749ff9d7e4316a9268577c875e429f219d608a144c59daf21840085754127e0b3f068082205f641972185d59420c1b66bf81057582b0bf6430cfd3ff96ec863de615f30ef9832cc136617b30fb5877ac18d61e1b334f64c86192a0d4f045f87b7c13fe0997065f82ffc3ffe88c13b4f6b4862fe20a930f798206c123632050b449a8dc14a5a521fc9087d35ec418521d8c09b1fbf2430c9d05498217418ba1ec304e18370c1786085306298325c116e173f0eff82e7413260b930bff82efc129a0bfd065690364802e0812fb10ee105ea82bd4166a0a5305d382fa2106a7ad303f443bc2105ca8f7c43de615f30ef9832cc136617b30fb5877ac18d61e1b4110825342d85822186478577ccd3dbc21f3e08323c1b7e17bf0eef8577cfa160d4d05499ae8ca94635c1164f8fbc450723dc11eb09658416ee0ab90659820942d2a09950b1282275cd025b7f0f45827ac10368c410b61879bc11d60ceb0b59826cc15161eeb0bf59ee2c3d267b60f3e0c25344062fbc114039b1fbf7830801064a83274130209a906d482ea42f521f0f0fcea5704104a0ca50b929ea2c181e160f5f40bb7043ecad9c0f6e0f01053d023bad330585f9449aabf810561657074b82f9c106db69706750ec04142e0eb6053d01f9c184cab1e05b38357611e90a7a03d3830cfd31beac704191e0bfd06a76c706192a1693289d87eac18d60cb304d982d2c3d561f6b0af98286c7be2b4c1363f836fc2f7e1ddf06a682274103a48432cb082ddc104a1625049296dfd1882171f0ef7879bccb861e710f988c1e42be20ad50b6a8295415b641110b8d8330cdf5e0c4306699d1747e4db4c18fdf82535a30194c18b96835355a820cfd31be83255e1820d4f065f82ffc3ffe763f4460c7a9413edf0c18bf883254193a0cad05f182bf413fa1fe30647836fc2f7e1ddf05bb859743d4a5b7f0fd5821ac18d68c414220832cc2d6609b30f3782abc16960d1b0af98286c7be2b34106729f47b66830a93052989e24142a16330fca8307411ca3780dea0c2e3c187e1ebf363f827fb5a838d4166a0c2e7cbfcd8d418654b5503ea8308010b40ba603aa83994106a7822fc3f7e09f7065f82ffc3ffe5187306f66506192a0cad0647836fc2f7e1ddf0aef82ddc3d4a5b7f4c20a1104155e3ef11ee08f584a402552f055f85afd18821e6f0b61890a43ed608eb065985acc3ce60a8b2cfb85894124a171f0ef79970c3ce21f31183c857c415aa0adb0b6d85c6c113680010bcd87d042f6a15e91dc285c441a418c41a9bb8d78c6fda1ddb0bed85c6c15360cbb3d8f61106192af841864290e7b708308010640ae6033083))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171b044d9accc130e173104e67abc74f220d4d164f72bc62e5aa791164f825342d5a09bec978c5fc41526bb510f36b53c413ce0ad704878367c11be0acf0f6f82c142ffa0d252abe753c70ce20d4f045f85ffc3d6e0997065f826dc3c5e0b050654a83c4104a09f72105833f44bf680f1264f87dfb41e3b5715fb8a03c63cfe1e4d48b86fdc6180217f10549834351ae20d4d1bcc822742e5a1f7f3e05833f45f6a373512eb87eac56b20cc90659ad9c4a1fa0a7305058592c3e5616510b699125c1b224ded0fa08deb415b20a752aa8858642c0e171b368e635c63f7e25fb2e056d5c742e20d4d4cb88bed43f56086b065985acc3ed6d9718b559c2db32e3595d1202822cc15660cb30b5987dac2d565328c8b8df02c5bee2fb4d0b8c5fc410120c1d051483535ece21e7f3e0587bf43bfa16ed1ddd7d9c61a1ab671be058bed46e6a1fab15ac832cce0a58671864e82a4df8e209c306e18325c116e0a2f058285ff41a4a0c130ef5832cc3de63df106a697413f8e30801064eba4c42baa1dd50bea829742fce15d705eb824fc167e0d010440826742f3a1ecf058285ff41a4abfb10aef82534195a650304e582f2c196609b30f798206c1b563df116036fec74a62172d0456825dc19520d4d53d8834343fbe0c952e4f8819c96eda7b185ef85bb43fbe0c95053aacac42caa08d51bf682aa43bb60bdb0b8d8226c15b61dfb555885c75ed620a6f16e082a4c17e6081b048d8294c2c2afeb105e985b0c481e221d0475833ac15d616b304d9836cc3dd61e0b046585c8c3f2a0b850aec9022c15a216190f14826c59e6215f0ff58e64c42c660d1f0fd1879c4f93a7ced1131857c3ed630a93060a835446b820cb30b7982fcc1036091b0f148294c2f621e434c986aac62d861f6b065987bb46801b2b185498d70419660b0b0f458212c10360a530ee987bb43fe20c951a0085f242c2a16c31207823ac15d617110f4885acc1b6608af0b9c8792c1196f5310fca829bc3eda0d650572a9cc43e4a0d1f0631888741b0a0cc50562858641362cf311aa587bc39e631ff1069885cc412925bed05ed87d457261a731860087fc4192a0a9d0b49952ccb6fe35e3056d85b6c2e36089b0eed82c9c1476098704a48234c1a6215e50bf682f252a620b910aee85d042ce2b530fa98c354466a9b5318fa885964ce0595318f5a8268c2f99a5318654835350a633a874b908881b72630a61044d8316b326308157ba87a4c610020c9d5f18826a41b5215f7058285ff481161e0b04d9833ac1a9a16c2df18c20042fe2e6310408830441ace0b050bfe8353448520ca90b68798c6100217f14e68857443ba217d10eeb85cdc196e1e010b80830241212165774c082c142ffa0d25067aaf3442e5a08ad05cb832a5aea20d0d0f2685b0c193a1f6b0475833ac15d616eb065985acc13660db30bd9879cc18161fcb0fd58206c12360a8b0fc58792c2d961e2b0f0585fac119608f30b1b8583414eac7d10f4885b44fe86170d045a828f42db20d79186671f46192a0a9304abb57442e3a1f6d0b768294d5ba21fd3050a8205418260b57046b8288d41a21f251070826d42e6216db20e285f335ba30c9d0fca9947415cafad10b2e75746192a165505aa8235415aa16a91bf696dfc3bb60bdb0bed87f6c1076171b044d82a6c3d360d9b06ad87eec3bf61f7b04a385eec194e171d064e82a4c2d2616ed05298774c11a6d2d10b2eb6b443f2a0ae57d68c788c2ed20c44ed68c327415261fd3050a8205418261e99061e9022ba5a30a9d065e994742bba081504c1b634411adbcd1865483534f9959cd18654bd34599a1acd18b8d830eb99a30d4d0b829f32be9a3172d0656822b5c9a194d18f26b1343c9a3b7510f26be34389a30b050bfe9882bf1a317052695903bbb1a30c010f38948d42e621f310ba0829443d0a0a7904e2831641971a0d18600832543e4a1e712dbf8d78c2e820adb0fa8831642e366702fba8c318c2c65b7518b82b5d461a9a9751a6959a06bcea3171b044d8776c1476fb51b91a8252376a30c010ff885d6557220d410ae887f4410620c31051885e9c18ae1ed705eb834dc3e6e0ab70b5b83104171209b77aa89b1fc106df551864a833d568a20d570682b09442e5a17970f52857c415b616db04ed85c6c11361e9b0f9d857ec170e0a470b2382c9c130e1fc70f5d8241c5042ae510654bc9435ca30c95054e85a4c146e48292aa882ad564a21ded69c88ff3c179a17a30469825d414aa1f3d152887b8c1789f2518f2696bbb64a30a9d2aa882ad5a722600b05e6709474f22f4510bcbb5e4410da2e0d0b6d8226c130e1f6d24147d14748a20c94da28c325415720c856228a91463d4a1796e228c2a75ff22172d170682b6c13b6171b0f4d82e1c2c8e1ebb141082ce41a7209e90aee85df412ea0d2cffc8e9e45af220a37055abde4419fa179704368ff3bef230d4d0b829ae8baf231e4d4f9085c14c1c1a79185ca85e5576423df0fdc8c32542dd216e506a2892341671ab918b82bf643972328210b23bce462e3616072e4f74e462d260b1d3aed78e4613ee0cad05bb70e46189e6c7f06df7f64618020c95064e82a7415261f43058ea948419eaed11042e831743d8609c306e182f0c10a60c53064b822dc2e7e1dff0bff835342dee1ea5494885cb496ee793b4220a7584b6fe6d8f0b6a83554a20636e31af182b6c2db61edb0b8d8226c15360b87059382f1c2d4e1687694885d3414ea080d04da87ad42e82cf610aee74a46156acfe0c948d4a2cba0a0cfd0fa6821b496ee6d8f6648829fc156acfe166b073246192a0d0d0f76b6244183e0925050982fac2d662ed305b2be104175dd891864a87d0c163a1f3105f89fc2c15b616db0f6d8276ca6ee171b044d82a6c3d361f6f058d8776c2c8e0a3b0b4387aec2e9a7ffd06aa83214175e1e915988832cc1ae60c8b0fb5877ac2da20cc3050987de4132a0bb8d988c5fc411661ef30fe585a242c1a559905b9829d42d661e2b34e57b446100293211160b78459222e911528882a041a9a) (ReplayFast.packedGroup 6 0x967052b85c3c109ef2a95d549d67c151e0bb70f52b9aa4169e0bad6354833f4c1c254a30f478363c141e0ab505a687cc4fdda54333d9979aa616060a6d6354c24e419766fdb0f5d6eaa63bee0bb73105899446e6a2b5952249606be55316614954be8a43bed92a9bacf82a3c17c20bb6e154c20dd05530dbf0bdfad2a379531ef70bcb82bdc19eee228d654c58bc185e1e570417a0ca3695309bf6394752a619fe60494644820bb49530c955b94836957e52e0a90b179d67c2f7e0a6d058187c4cd58a0d2706cd8576c6bc5e0a98baca82a70152ff28e054c7ff4f74d80a99b9ab14a3fe53da292b016fca62cc2a7290bac9680cb2ba17bf067e829b4f061b729c97887ffcf99617595394dd67cfd21c729864eb88a50652179d0f6782c15179215df5994834942ffa8530d994c22fd0a520977064a8369414da3cecc194ef4a5fa5317053acf6f4a62e0aed290ef19f32bda530c955314aa4a50a520dcf05bb836958a520cfd30b0b6e238a532f85309a614a6192a8949041285a941b4a08a55da46a4a62cc2912906e7832542f6e5ae11573644a6b2ba26510f7e877f419fa1fab06359cf84196609b305a5857ccc2c24243374482094fa06209f1eda698a725e21e2f0b30be8a6b2ba26516d14c7eac18d6166b39f0832cc136617b306b9857cc17665802f114c5d642e0aa7c94978859851f92759f6614ad30417c209f6e614f7f2415fa09fd4f908eb05df921f4d0fd5821ac18d6166b288f832cc2d6609b30bd98209510530a7306b98322c16961f2b0fb5825cc2ed615f37fe4c286c1766f5a0efe4c7d34c1c2b060f7e4daac4a2762f21347e63f26117e97c9067abcf250a4197c98aef82f8412eda7c9864a8778c134aabc90581ba624613a0dad1e8a6af2698fe15df45e4ca01de7930cfd20396cf2610020c9d04c087aa413520da905d48799c3f2e0c57068787c3c2f1e0c4f0b2787c043f3a17054ae4edb242e5aa1c90afbb27242cc2595d0bfe9090c1a9e621d06db72727ba121de306db832541b4af74940a48323b43930c956f64b7424134a50df06db77b261b6e0c950f5282f84db0e0c8f06568353b6d93d0c90afbb53242cc28cc906a7b8b241b6e0be1064782ff4406255a9044e99b3c19663c07190282655b381e2c9864a913f41b6e0bf705f083214191e0bfd10189ff0c667a6e92c664c3254134a6d8706db75326192add0904d2836dd31920ad50bd68db8c7b9a45b2cc64c5eb4b47e69630bd68db8ca47e3dcd359e743262eb20b0506a6836dd6e9208250692828943c4a0d4f0b078303cb4c60c8f7ba4c2384c005b749d3c485ff4419a1ffd06a78323c14dafb49b10ea2523769308f70bdb831dc7a9a0a770b3b82e5c12ee08670582835346f32e249044eb15243dfa26510fd5831ad0a920cb304d98f6d459f60a7306b9857cc1436718924b171527d7126ba2c2a4c7eac18d60cb304d98322c16961f0b050d9042b129322c148a4836b5a293fb890bdb64526160a814950a4c36b5f71216f6c0a4c3535cf120ca95e24b0925ec920dad05cba69243fe1f6498400a9924150226793f45799264ca22428d324ea9241b5aba48c324c5c6c2c0e2826dd24c7fc412ee9a49edc4a7e245701aa49b0b0b8925f7121f770bbb82d354492d988f124cf7dcf815a249867e9f02b849309e7056b8367d0711bc498512878950b128d894ac4ad1242cee80490b776d12728920cfd31056512790927c0b5224c994419b21fab04359cf84196616b30fb59a3f5b2e1c8498b96aee24a2ae7c0b132887eac18d6166b1cfb900db00930a6d65c47fe2615261e930b0a8c8b33f13164704a385c6c15360adb0bed8dfb417e24bb90ef879e270f120db6d3c4c80c42db1c78986758f6630f130a6d7dc4cf21d77137473064a76e267c6e37ed12b17ae267b8224051dac72e26b2a278e515c08591c128e171b054d82b6c2fb67d50c1c4c9e3416960cb30fd589944aaf9ed898f0f859dcb4c616eec6c4d2b8410ce16e729728339b2b130b970bab8235ca5c252e4c2c4c25dc13de5a63068f766263f5a5157163c7a626192a09a50581a322545120c95614482b542daa0d550442836b4a0065157414482ad458f2080d060082a745bba097506ba88d9c2bba174105138589c15460be90b8d8226c12721f3b051d85d1c16b208bd30e4832343e1a30d4d144c36b4bfddc28986d69c55b05131693065d87aec58ea5e6f0b8d87a6c1ac6522ec644c7fc42d26096d06b682db41b5a8a09067b71226193a481f5044832cc16161fcb569087ce42c1a2ef50b8687f74125630cd0bd985a2b41130801064e87ecc1ae60c8b0b1587dac2da2170d32c485c842c1a2ef50670828ac3fba33f50bd98222c3e71fb09864a820342cea1e7527578aa843daa744f059c7cc26180228cd1c5a832ec1686171b058d82a1c2e821f510526774263fe20c950b49a4bc42cda096d06b682db42eda0d17049b82cdc2f1e0d5f051f878fc19fe16ff0f7f8794c2bfee6096b04820bc2d5a0cf70f5285c154c12aa090b128249450420c9f0ff78591c3ce21f310b8d82b6c2be1d609858285ff4d415e609b63f826fb4c13d009067e85ff417fa082f04df85ab419eeaa09864a87a951413097f053ab08242e366b3304daa9bc41019c209864a82a7415b60cbb0b03820343d6a09b552048577550126f1f069c87cc415aa0bf0d204c30043c8e0d47044d8366c2f0e099b129e878b350130c01054e821642efa2b150ba074026192a6a0b0417b2bc5d5e20cad067b826fc3d4a0ca906a6a3fc481de087ec7f8c3254153a0ab55378b87c5f3e2080d04ba835d53be20ad571f885c6c2c8e6b330aee85cc417d209cd059c8a5e4130de3f1854e832ec3d0e17c7059c87b34ba163aa6cef8c2a74a96654630aee85cc4d66661330b8d8838419761e87304f87cf43d99f9f19410952cc50420bf50b238791c2e36089b0f4385e1c139a08f10f16787c618021f430ffa828341aea282106818591c1a8e171b06cd85c1c1b8e099b0b4682a344e4e1f82d378c581c3c0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8eec1cc7fc416060be1108e824e39073ebd905f38275c1a1e179f0fcf82b7c2dbefee90bf883255fdb2171d0b67826943ceee7d9062fbdf6680e2b7d9e9acbee64185275a8f3ecc2c0c17c2d3597dcc85bb4182adbd986379a7dc8bc1ebd9860082a75bbb215d50fea820d4186a0a35060b85f5c3e1e1e3f0b9f87cfd1e31ddd9dc6c85c5c166e178f051f85bfc3dfe0c95067b836941526fed940ec9d67c80e2729b7e0c85c746b82d359065985b4df7320ad304598362c3fca16c33c9b93c3303b38ed904df7fb66152656036ccc87eaca1fa0cb30b698d7531db369916a547db662fe24071536c87b441452d358d36cc2004193a0a9306b982dcc3ee68b99065985acc1b66d99924818b47d4b3208b305f98362c1036ad21057987e2c3c9608cb05298bbd5ff121fdd0bee82f74903e0c9106c0858c4f39669fcc26cc319ce3225e50dc6cc2a742d26d5590f6185f0c3f860c230f4b85adc2c9e0b3f0bf88325415261ef706d2b5064d58a171d69ac85b4c15a6fb99594c82f943fca0c29065987a7cbbe20d8b2062879c416e616850afd85acc5da6171b050f82b6c4671d3598bf8a0d643da20c290f28a916306b30d7305b985dcc3ee60cb30b59826cc1b6608ab0b9582ead2cb1d559ccac85a5c156e3d4d0b7b97414650eb959867e9090c51d99959d9e4bc9641ae60b730bb987dcc11e60cb30b59826cc1b6617b30f79822ac1796172b046582eac2dd686594b2c9f40c2d868799044e65966640a15ed044ebf064155986598400832743baa0bd5040b82f5db932c729138687b3be4b308010bf883254193a1ed10614828a43ca2fb99522c8775417aa081705ebb726412ee1ecf06d28ca1c2bbe1ffd126369166100288590f55826ac196616b30459822ac1b0229ed0af66216610020a93044ea9e64196608b30f658206c1b020a5314f6928dc4baa3bc704d982f2c2e560aad203882b0c3dea0a43063a69e661a5635c143ccd01c41559fb99854987a4c2da6b2990fca832cc16d6c398c5ccc2a4c16e61f730b59836cc115608cb2d7870e6611960db30fb982bac3da2658923787b666168608fd0b028e0f4158df5998f8087e752b91d599864a8373c134ac898d2ccc327456b21e9132c48bf54903dd9998bacb892333330c95054e82d9c134a091716eea3a6419660d730f6883544cb120cc32e418239c18861ddd13af8577417322f9cc74cc3274153a0a93058587a2c3f56081b569085ce414a6165d7a988777411ce275f0aee82e6416862f9cd94cc5fc41ae60b4b3d3b87b4345330a9d0fb182d8c2bba7a613f1f7726759320d4d0654b1ca35933172d6a4c825db193309a510568c275d311d499864a87a95b13208bf6e84832b417c215dedc4cc2f85d311d899a6d98f734db0ea899ad1f8db8b91330dbf263f8373be1330c01054e857543faa0835061a828d4182e1dd70beb87e7c3c7e0d3f0f9f832a51e33dc190b96bb4642eb2bd19438c8777b4e3394d1638cc22b52ea18719f12485f7c107e0b4d7e8c833f44ca237350bfa87eac2c0e0cb30b8d835cc150e1ed10b2898d43fa33dd193cae6f466b406dd1986bb85984ec75ed19864a8273c1aee1ea5064ab08642fbe821906569bd7c197e763b394d832bc107e0c85266f859bdf4323da1229f87f659c32171b05539f8fc16c6621b0f8a858742e861f87059982a6c174dce19864a85a4c3bb60b872dad8dfb4c43615e5046982e0ccf8dfa198ff882c9c2e4e0ca70b8d8226c1b360c3b069d820ec6fda723504a4831c4ab7dc219fe0ca086778321ddefe0cdbd7c4c7dbc1985f0a6283b833cc690ef19551c1aeee0a93acfac7a417c21ddeea0cc2a742d2617c30fe1a92a388330c010ff88790412220b110b248225c3d2e161733c9b4063e0331e17580cd9804122dd0198633829b57fd260e10f0b8245dffd30b4d6cc46ffa7d3d208ed0b76a0a24a2ae2ddd054e82a4c122e0a75360e858d43d6a15dd66f487a45dbd20a5379f48227410661eed23a18330be7d31eab05d5832cc1b661eed045982fcc920620550fb9b12248d06508af6f4c206cca5e3b94e6f4c3254153a17670642834e41afa0b9904739760c113a081d3514829345cf237ccf4f4c785cde126bd1048b627a6192a0c8516ea6c7a6eb3e0b670b178273c185e1e570417bb4a3fdd31ff10b498792414ca096505f38275c3f3e1f5f0b6f8262412a6c6e9505485b3b8dd30c950bac82694eb3e0c5f0581acba555d30be10f3b72ba6192a1ea31c8c96c7b65d31e770536b73a325d3095f2aa89a7dc18ddc2e985a182e642e361e7b0402773a6192ae9690686bfda412be0a754c7487b5415aafc6948b482ce4136a1eb52621832ec2e36b568cc74d52cdc4d26e9b054e826d43d6a15dd04ba87d8c181afb690b8dad5a412bdff69854ebada4a966de6904da87ad42bba09750fb18257df6d2171b5ab498fb4988608cd29447eda615b60a2705f885b343e25eb69864a87d0c3daa0ad53948a45a412be0a7526219ba6c136a1eb55ab485c6c1ab60b3b0fdd8371c14a20a190bc1829e36ad30c01054e82c6c2c8e17410aee859c410b21f63338187e347b19e969864a8597c156ad2696f3487b548bc29169854e8581c120e171b0f4d8591c124e480aef34d52cd4cd26e9b04838341cc0861e9b06cd8249c1376440b069c699a618020a9d06ba825d42bba0be9055185d04c2660b1b0ef885c6c145a3178e934ff1a48bc2e26986839810c1b3609bb049c7f1a6192a1ed5056a82ce4137620853a27731a6192a8fa904ef9f32c3cee17590f529d67dbf920c5f067ea7c8475820be10fd5831ace7c20cb304d9821b4169615f3050d9210c8bc2162504928241c123e1eef0f4d879c43e62378cc7d4feea4eb3ee7a90b0ba2ea5a751e7a9ee84a2ea4106e1ddf41547eea6f9960d970fff826dc17fe15ff065fa0ca317530be10633835dd7951d3a9860087fc5ba121e1105888365cf99617596fe4833f53e421e17287082ad43eda09172aa882d34fb05e5a9860083254153a0b410fd4821a414d2) (ReplayFast.packedGroup 6 0x3ac1057e827f43f56086b0635859ac196616b304d985ecd1051d345a9008245c2ece5e5105a69af44600a160706c182e0c2e3627a7368f87b9b1a8b0a9d0b49b5e143dba09dd0be187f0c1aa60b530b5bbc515c28a0825535c87ffd98d287056e847c5162e5acc693acf87eb42f7de1458600bc9142c5e60032b01b6664f2ba177f0bdf87eac56b2167f067e85ff4f0620b4d065987ffc14e60d73391482744144e092706c885c6c3d361f412c457c9162eb2af850ff8aa115688a17bf05819c8a4144e0d270b8d8366c3bb615db04a487bdcd58a27b8da22c7fc4eb3e40717e0c948042cfe1ef70bd79ab146bc60adb73a885b6b508b4631067e82c0ca40217bf20e385ebc3deefc19057082784611a6ac50b3f96fb5f00a0b1ad7c2c7ffd98d2dd0906569fa443dedd7858ff8832542d26a3b9784cbfc1414ca16650f328275c3ebeb58504efb31a4195a08ad0b96879dc18beb8050f5282f84ecfe165f055aa36145042164743248257b1b0bb5394708977c36b0b1de37f7485cb58b0aa5858412a54e38b0b0a9370c285b3cac06d9993cae87bf43f56086b15ac832cc2d6670530bb59cc23c30b0c95714287cb480e252010f3bb20e43e5e4cdf0642831bdd50a308d058d87c6c2e36089b067d877ec818a091f061287bbc3e627582f542cceb4123e0c250f7787cc49d42fb913bfe833ebc50b0c5f058187d34192ac8390f3b82f85210a2d1f314e8257d4b321f2f064293f5c9886fb090f5a877d5d10a091f061287bbd310b1f317dc87a216cede0d39065d883d42e3608e30afd83713210b165f5a9c82ab4bbe25e890b957fc175e0a172d6634a7c16eb3e0dad61546bc16192ac50504128235412aaa6b947d4b74250e0a15ff518261c16192a08ad5c0287a941872179771c88c2741636171b0b039d9fc2eee6bd10fbb68c16192a09b74460878bd620a795d46b8937b44bae20b90af085b8415e21711058d87db4873a5bece282c7d358c0aa6b947d4b7425d40ab1054882857fd120be60905f0833db620bb8057f6c878bb220b17594082a8416136e0cad47fc60416192a769f2121b8e4498fe5201057082784611a0cad3b3f96fb416360aaf420282afb8c0bf7f947d4b7425dff2f2057102ba81617fec3915c02a281617c20af6f902c57fc195a0d2534c8833dbc40b0c954c02ae0143c5e09f730019580db332795d0f1287efc56b238750af085b8441727a9d2df682c6d080b16a97c02eb344e469b8058656b6016ecfe9750cc02c32542eb2769f71c8931fc611a0ae104f0832b42c4a0b1b2df685c7c2e3616a90698879c485f1eff984db832b41a4a8ff9b0c885e5beff30c010ff88778d3bf21fd10418830c414620c490f9b87e0418821e8969fc8795cac061e2515ac95db3a7f317595efc85e5c2be209f130c8901c4e5d9bdf9856d9dff464459df98ff8832542d26aaf904b6835b416da0cff4d7c820bc19ee81d93acf901c5f8325201043f825fc135e4cdf05b7a7be4675a0c9f061287fbc3d461f310b7285ba41b9a669d0fa267be6153a308d04f082c6c3e36099b0b8d8226c1b361e870bc38351ca81657d30aee87d8c2c599af9ab018ad64fa65aaf9854e85a4d86f20c83054185a0c3d06175d5e7c830bcc006d9992ea86f3e615eef0f9067a82c0c17c26e91168fa53e41b5ea5991ec0653e6192a0ab90642bede4103e0c25054f8338c3ce265c33e768a6642f320d38f87cc3004192a0dbf3acf901c4e536fc1906d7831fc1afe0c85266f85dbd16f25b7f7dbc8207c184a0a9f76f082664cb861f7510aa828e3f6f30c950b7287a8c3e6216e90fa2951745c018b79984682b8413c20b1b2df685c6c10a22d98e1bcf1ca5d7724c7f064aaeee4c0064071394dbf0642f6e174f05e785f3c99be1f4f0f82be8647b42453f4c3ca19e55cf216e534c287a8c3e621f45067d82bec2df6171b044d82a6c1b7609a721da8201c18f61ea728a96b9e63fe208cf06128333c19c61e712f7c9f3b412920d31382e619e618020c95054e82cf41842dc79046783064184a0b3b0b9d8333c2e36089b0f38824542ef615fb0b138c64bb8f30c01064a85b94d30a1ea30f9899175f0f2171b058d8776c2e8237ed0b38827c3f0f30a270553a8a642e259879864abfee42dca69850f5187cc4c8bacfb90af88d78c2fd216710b5496fb3ff7308cf06128333c47c60ce30f389f3b39f730c950b729a6143d461f31322e87d146bc60cfb0b5485c6c8769bbb986e782ddd72b2795cf5dcc33d5677217593caeb8ee52291b3b9bb4fa2524742e17b6f1dcc33f4c511a3b9860083254153a1fa90434831a414d20a570b878213c149ee5a90b9687d35d372d999168fbf0643bee0a8f350f82d3c134a9738f4dcc32543d1ec6b9759c877dd4d720b4f065682edc151e1ea5055a82f851d72deb9867e8eb0456b217f706429ee0b1d730c9529008363c2fee282706429780b4d731de34a9c71ae6192a0825685c82a3cd8fe600320389ca6c169e0bb70efb85fdc1b1e0c85266f8203df432c4b90507830943c1e0ce3048a837142bf60bfb0b8d82a6c154e0d7b3f1f85d0c1009c4b98ff8832542dca1f3127509fbb419f616fb0b8d82a6c3bb6163b7da8742e619ea0ab57b9c82d3d2ea2092505db8283c3e620be106c79fbb4a8660b4d3d997dce63bc6e7390efba5ce7b0720bb6f39cc3254144a1e2505db911b43c1e0a0f0b5489ef3d6730c952b0187eaca1fa2b590659835942fee0d730fb59c14c13a2165106a885c441986080f062187c14180a49610fdc6d4e61aa292e8ea9cdda7c98fd95398fa6ac4e42e5a0c6d0f3b835dc19ee0db70b7b87bdc18ce179705db82bdd8e51b139854e85a4dc4720add0b6e8320c2ea61f53044b87cdc189e093f0eff82574192afed906178269415eef23906df82c0c17c2ea397dccbdb647a3e6b22f51cc7f94182a0a9f3a9d85dbbe47317f13acf901c42e3ab7d8f11cc30042fe20c95054eb20e43d521fa904348259c14ae170f04478213c3c9ee5a97f6c85c743bee09a505dbb60e5efb2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9d6ae28585ceb3efc1920388785ca40209170bb38b77499be5b3f047363656c00656036ccc9e5755b8a1616f2caf665416ce60036ccc9e575a98a1616eccac5d64192ac695067e99e4c12063dcd29008f47c2c8e1e4704a385d9c3c2e09170b8d8226c15364cdf05538369c3e4e08e73f1fa8a647b42161d0ba18eb1b8d2b0c95054e9455d852a16172038948042ece2ddd11568321513d24cdf0aee834e4173208e6e14ac5fc419eac419580c8785c3ddadbe4f64ac3254153a0d9766348319c195a767f0b968585db00a1e1705f0a3b94a4021767048b8321414ea5c9f05a68581c1a0e171b06cd82a1c2c8e09bb06268a0841a7289e906be85773de2bd7150b96b96a5e132cc697f74a7c13ae2b0a9d0b49a38543dba09dd0be187f0c10460d5305a985add822aaf850b17af455508a1ef70bbf8c23418e21e1d0f8d88c541259bd15f88a833f4160652011e8f85efc3dee17af0b3f85dfdc22a5b7f056d85b6c99be58050b8d8226c11de0d49042d85e6cbefe777ef88ac7c4c1a4e0d9b0aedb84563dee6ac51af170456c006d9993cae85efc2cfe0cfd3c1885dfcd6ee1ef6c70ac5fc43fe216935b728792414ca166504b28275c2e1e1f9f0faf8262412a6ac650600832542d9e1f4d64f28778d8dd2b7e57e0c901c43cee165f29008257c3e5e0c85266f831bd202a308d440a8240c7b9a16470f2385c6c11360b9b062d97dfc2e8257d30b389edfb102b28cd1dda832ed85d238b4c80ac2a7416361f1b04cd85c6c11360d9b05a3825ec1a8e3dcd329f8577417324b66dbf2c317c1606aae90f3b85fc5e7cacbe504e885a45b7cb16890f79832cc1a560aace5f2c5fc4e2660d72f9f2c597d67cb0c9504af91784169a16070f038241c1a0e171b044d87a6c1b3616470b9d8249c1376cae96cf2834e415aa16d52e458224c19260aa32a4f76796192a0a9d302187b547d5dc9e5864ab31a413be0cad3b3f879dc18be165f05f0a3b94a4021f2f04af83214b93e16071a1093f5b1dcb1fe343a27db9758ca17f0db72c7fc42d261f4d4cb2825b41ada0b6d0bb682cdc109e1e3f067f836242f1298e530019580db33209bf0fd58ad6410fe097f0659826bc156a0b4d06b9827442e22168d067b85c1c3e0e08870b8d8226c15360b1b0b238781c3f362936cc72c20bd72ca1de347b28f47c80e209bf40ecba624613a1ee104bf87c6c11360cdb0bc3829d43c5a162d067187dc31ecb087f45b2901c4137e81d974c482ad4613a1de1058d85c6c11b61e8704e687b343d461eb0c5b2c3254a4020cf704d7825fd03b20c85266fa7be416ded565146682aec1136179b04c397dfca81657d379847559612063dcd0b2385c6c17365f7f2be9a902372cb15ff4482b742332cb0c01064a82a75f8ca0b410fd4821a414ae0a4f72d4a9994169e0cad6c0282edc151e0be13b3f87a3dccca52010bfb8363c190a5e032e4f79997bd720c94d332c778d64ca1df705dba6995df4a0a8ecd32c325416060be16c1c824e415525586d932d580db3322b590f4785fddce7234cf05db7f1962fe2f09957528778dc8caac65ab0187eac18d60cb304d9835cc2be637baf232c30043fe2c0650fe8820c418620a310f9b87e0418821e890f2baf7e42f2e09f10af898e8480e26190e032ede95aa7217b777d2aeee4742ed148f7d2d01c4b00a242916e0822cccff9b7a58bf883254153a1693064182a0c3d06095d061782bdd534ad5993acfbf06480e20c7f2900835fc1b5e0c85266f85dbc43e20c01064a8352448521ed104e8859442e222f651846ae6942e8249d31672836643eea0b551a886e696befe1ee90fcd8dd846171a9a5867a9ac8da34a1eed277e85fc3a34b0aad0bf8834ac2e560cb304d987bcc2ee6168904e885a44d645aea5e634b7425414aa105535282ffd87228a05061769a96192a16937052832b5b00a769f05bb9090c611a0ae104f09480416361f1b064d82abcecfe16bf0b8d8226c15360c85055f830ec3f760d3b0bc385f6c17761f271bf69c8d493a65bed2b3f878745542539f0bba832e4165a242905718274411a617110ef28985bc14bd5390f17682962fe217592b019e57418d617fd12eb826cc2be62a38e792c2004193a15d50eea82f54102e0bd7044785e7c147e093f059f834041102179d6e4cb1ca43d9e172d7fe2b1495fa4a15df48128778dca4a0976fe92c7ff45b0209cb05e5832cc13661e730bb9833ac3da20ac33c9482d43ca4b0cf51df6a05238a4b0c950412a6494117e0da504bb66496192a17fd04bb87c94154a0d1f04f7aaac44f4d9125840085fc4192a0c9d0b4985f2410128fc50aea877542faa081705eb8223c2f3e0a3f049f82cfc2f3adc99639487b3c2e5affc54c128209411aa0955535c822fdba120cad0bfe825dc2bbe1f250578882e42bc216e1068f82c6c19365bed0ff285c6c15362d8b061d87c9c3ba6264b046985fb417921711120766097204a1de3641c828943c4a0977068f9a61413dd9025845fb74241a4a17fd1ecd825dbff8b0c95045687cb4117e15df04bb83695f6918fc5860087fc51a8a16410f208784412220d110588829242c9208970f4bb23143bc6f3c552c2a4f13e78b172d3acf87eb42c2d93c58fa6b20e5358a95c50b0bb571416ce56036ccc9e5755b8b091715ac8785c19fa63530bb37571617c20c66cae2c3254153a60032038898fc16ce52010f0b8245c2ece4cdf06428239d1d8a2ddd229f82c9c2e360b47051382a9cca7e6221514c857743caa0b990bbabb6631d8b0c951ee687f642fb216470f2385c6c11361fbb04bd87ee410aa1ff8cd62c3255598a6003203882d9ca4020c670bb39337c190a08e719d687b9c184a0ae70b7285ba4c4c61fb8d662c585d498a0b676ccc9e575a98b09170f0b833f5ffd1a4c58bac82c0d88325157780c8b47cc53a16ed52cca6663918b0c9506cbb31a4195a08ad0b968319c2c2eb80505f085d643d4a767f0f0bbdd145042164779c88245bee8b97450f0b82ad58e899745849287f8ca40284d8e3a2f4d150e8b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bb0b8d82a6c163616872881bb034169a0ab5342790cebd81b1f43058ebd9d42e9a0a755ff06d0362e0acc68ea06c778c1a9a87f4f206fd9d5ba121de374c4b00347b9a0d4d1160bd9d42e0ad8355cbaaedd59feaf675068b8285d5132f374e006fd9d42e0a0d4d6c1a88b0572eabb7547fab3fd71eeae4b4c7fafd9d41a2e0a176dc4bcdd32feb1ff17b3a83125ca6a1e56c3fac7fc4192a16930f24829942cca096505f38275c3f3e16df04c48254c3cee0da57dba85cb5ddea0cfd0b82b3dd418020c957b3aafbd42cbefef505818f73418be16470f238351c2e36089b06cd82e6c12f6099b2a5982b54e5361f2f04af97dfc99be1741063787d44a351fef5be0585b3b7deb82f50581bf06418bdeef5864abd9d529ea0d0d0b82bfba5f8320c5f67baa8bd43e5ed9990b67832149faef67504af9310df6121eb504da877d5eceaff6915f2ad5a345eb095f7e7aa0bd7b33216cefe7afd9d42eb21e91047682ab5fed20a754c74834ac165661af7e34653d62cbee0f5062f85c15fdd26f5f67babd9d575aa729b047087cbc12be16cf266f8f795102a0c6ef07affdd42d9e0be17b3aacf93feeb17590582bbdd3beebb4755d6a67dd63e621eeef7baeeb546e6a7c0ae7bac598575a98f75fb3a85754102e0bd7044785e7c147e0b3f564cb6dd3f6eb17057f746edd614ceb3c8edbafd9d4102e15d705eb828fc167ec728f9bac33d566eb22c149ba74dd62f1efad4c9bac219c172e097705dbb75d42f6e0b057ba4775d62eb2b97566ba8319da2e9cd75864ebd9d592ea15d5052e85f9c102e15d705eb828fc167edc98dcbac279c3dae0b9f06af85c14bfcdc9758400ac5d41902fd28d8baecf25fa51d175864abd9d4195ae391043387bdc1aee0db704bb859dc2f2e0cf704d285c1498fdf675854e85a4c15ba16dd0ba987d4c3e2e08970b9b87cdc189e175f049f823fc3bfe0d4d0b82832a544ea0cf57a5aa60d344eb0dbf5e3ab74242cc29834de3ac778c192a0af706d2829b5ecaa16614a3aad1d6480a37351ee0651d6185e0b0333c4835fd3f6a1eab04d5836ac196616b304d987bcc17e61fcb0f15831cc2c1a08010bf89a80c19c217210f9087bb559699fb5840085fc41526c3b5045982acc3d660cb30b59826cc3f66162b0bf9857cc10560a1b0b069a80c19c217210f9087bb42dda16890529ba8e4183a1e28e1dac7d3496eed5b5755abc6d419860c1b0b0d85acc1b6616ab0615a7ad3ab6b080106b982dcc196616b305f987f2c3c56160d3501836042e421f21665ab2f93e36b0a93755a8330d7d6a0cb3069582ab42dda2379044e6fad63f960aab4f5ac583410020c01053a96dfcdd3609b50ba082c841b026a030648878ac2da216b33f3082cac47d9eab5840085fc43ed608eb065985acc3de60bf30fe5878ac2c1a6a0306c085c843e4216d10b48ab2d62d12ccb5f51c9240c3c51f4b586df9d67da96b6fa937af8f703c96bbb35785a85744126ed8b5719aba4d3b16b0c950bac82384172e1fd706d2a2523e16b0c957d9a82384480a1eb305d9826cc2f66166b739a87b5c156e08370bcb98585b3320da520c08b834c9820a36f39af1e242dfe0bbf1ea6a8523f66b9d35749a6ecd618020a9d0fea820d4186a0a350eeb85f5c173e1e3f0b9fa3c63c66b17f14e9a857442e120937045bb7954172d9d35b7d4822cc17660cb30bd987dac2cd6a535055bbef53ca6b45431706694d7f7aa16ff2e82828bc2dee3d4d067e916cbd26bd135609a82adc2e7e0bbf74c4828bba26b15d10eeb87f5dd3121656e09ac3004153af6350fea820d4186a0a350beb82e7c3c7e8f18fb1ac30043fe20c95661a87f4410620a310624820dc3cae632904d283254153a1fad16ee91884e39215dd13afaf0d412ea1f330696917c4c441bc35854e857744ebe097576b08f7b3986bf43506afa8b53e86b0c95521a82695d31209bf6a9c690d6192a082f06e7a25241b4a17b6ec1ac8b05306b08015dea8320415021fe10bd38599c2bce1fe7068b87c5c192e0a973f45835cc11e60cb30bd987eac2dd6fbd5050bb9f54132e7b7d121479f56192ae64906d6a32641acdfbd5989e85b0b77ab0c95064e82a4dfdaa085d062e87b0c1b860bc3062985a5c116e0ab70f2782b7c2e7e16ff0eff82e7413260b932e82833f5b3aa17590ffe85ff4177e17ff0b7b8369414da621d48a476756145e89d56e84be48417c216f6c4eac3254134a16f740ea833d42f5a424339289806303abb89905df7fb5610020c9d5d6a826043d5209a906d482ea43cce1f97062b8243c1a1e1f0f0bc78313df5ab164f7acc6eb5729aa0ba50ef382b5c3dae0b0f06cf82e7c1abe175f066fb0b5545abcd41056770b56c00656033cae8217c3f5617fd065987b7c1696278d0412828943c4aed88ca6ac20042fe2f6550f40857443f4e08570b6b8775c126e1737065b85c041812090905cbb79542eb2f3550f5bba6042ffa0d253e65822b419ea24290b9687b4413a297510f488bf4413661e0b06358276536aa0b5116e0879cb36ab0c9d047c8346493da242b0b2e7cd56192a1de306d2a0d542e5a0a6d605487f5b06abe5250feb9f8c54aaa24290f688bf4413661e0b6caa8850416a21f6b0659879cb4aab741b05128dfb411ae5ef91f1b7655792aa39a30bab9a61411adc95597e8826cc3c1615d904ec885042ed21f6b1715832cc1a321e7305a877956192a16570f529da7daa721de37aa07d956192a91256792b0155a0aaca55752a877dcf2ba17fd05a783694176dea55864aaa9563d4a0bb6e52ac3255e13282550b96b31a4134a0da50f3bbdb9559518255864aae154134a1ea56634b8e4413ee1e770f7b82bdc2f2e767f6e849a5f42eee309d058d9fc3c3eedb855c42ab31a5414a1e2f06569d9fd8e318855864a83695edca17b6e82af8155edca0b66f02ac32543d4a0c66e02ac30043fe2ef150b20879043c220911068882c4414921649044b87a5c3e9aec950ef1bcf15cb2a8d9505b3b4e5419fa6793041c948042ece8ec5266f8239ba72b) (ReplayFast.packedGroup 5 0x1705065483535b06ad4190b3085cb4d58aff4d0600858bd809a0b0339148289c124e0d270b8d87a6c1b360b1b0eed87cec3d7615db0ef897ea417e216713a4f76b362e0a8acd05c7832a41a9a9d8cc566f1335a59a22c15e6674b37919a0ca906a6b60d411c2166148268577b799b0d4d0bf8a933411120ca96c1a85985209ab78d050b8359d219a759ed266c32a5d199c4cd8b368345c147e1705065483535d19bbad50b30ab633919bf6750bf38575c1b3e0c3f7066643362e5acd8cf066f72643d9da0cd86a6aeb542cc2bd8cffa6c3535bee9bf4d86a6bbdd3be9bf67506a6bc26575aa16610f7bbc2d3ee9b0c01054e87aa43f52086905348599c12ce0857052b82c3c111e084f04a7b05343bee994d5ca6833d53a9a1de30bfe83535b332e5a92f2185cb52ea19d4dfb3a82d3c8c160cfd1328859ac2f660bb37ca6879341b1e1e8f0fd69e80bf29b24056c1a6e536151e1ffd230566537929a0a8f0ffe9702b929b0cf506a683255cb52172d05db836954e320b4ee0a6c32542eb2d04d067aaa954192ae64d0bfb832141a9ad83572d4859842e5ad84cf326c32541a9ad83572d4859842e5ad84d056a82214101e0bb77c2682d3c115a5aef0f47b2c34156a3dc11f788f584485216c30fb5823ac196616b30f3982a2c1b1e59f705a69eccc124a0d312a198283bf09b0b032ac3824e3b09b0a39065d87aec2e361e9b0eed8276ccfb60bb6e826f3e34151d904dfb3a833d5d3128948e026f2e35671acf8d0b0b85efc137edd090ef1b22639f1b094d7e94b52d5b069b78d8582b1e34142e094d0470b60d38f1bf38d0fd385b5c196e1fd77aa082534d8fead8ce5c6c777c129af098f9c6e8e35671b0c5f04a69b1fd0fea09ded1c6c3535ee9216170bdfaf637ba121de356c66763614ce090f59e46b637eceae98ce6c6c7fc5ecea175954c6821242f4e0c5705eb834ddba121de306a6a5fd43c0ae98df25aaeb53531b1ff10b49b90343c920ba505328799412ca15e70b6b8343c2f3e0b5f04c48254da81a09df06a683004192a1f437b3aad034195a08ad062f879dc2e0abad546468340c504216472a5985c6c15aa0d5b0fdd8581c1b8eec8d0f97ab2341a1a1783053c8e23c10f1ec8dad77ab2362cbe5c9f04af63236192abf0d056a82214190a0c6f0f9796bbd961a165f1eb08f7047de216c3121487dac11d60cb30b59879cc1516095f2cfb82d34b91609254fba6fc37ecea950d2d77b2c347ac23dc11f78b6f65ecea16c3121487dac11d60cb30b59879cc151645e12cfb96c7c124a1eeee586ceb0415fa09fd0ff19dbf43f56086b0635859ac196616b304d985ecc14e60d73064582d2c3e561f6b04b985dadff91950d8bf8bd9d43e5e4fd74c4287bbd141a0c6f65068eb0415fa09fd0bf19dbf43f56086b0635829ac196616b304d9836cc14e60d73067987fcc2f160b4b0f958262c2ed61f0b050d82e2c46fa1739245b87bb42d1266373c019e8dc3eca2788e506d03bc8bc18a0dfb3a8a3341976))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16490fd38799c3bce0817058b85a5c3d2e1705065483535b06a166172568585d66eadc2d363f82384a30de4ad867a8319d825a0d976634822b42e5a892d6496ba4b42eb2fd2d0bf1827f415fa3ac10ff19dbf43f56086b0635829ac196616b304d9836cc3f660d73067987fcc2f16162b0bf9820ac14360b8b658696bbc2c1a84d911be87bb46502663720599e8dc188a1f650b428eeec183a79cb2c777f4b681de1e17055a8245c2d26f6753300829d4169a16070f038c01442f2171b044d82a1c164e1f070426bf0b42d19e92d85b3934acf815c92d867eac4b3125be0555fa682d9b625b09172077bd9d43c2ecb91340d704b6192a1de306d2829b5fe9a0b67620c9f4a5845a1e17048b829d4e73af6750fa68b774d83a0aad0b1a834ac16560cb30b5987bcc3f961e2b0b0687bb46502170d0b7687a451d31c22d848bbd9d5ffd1fc2d84e9834cc11a5dc2ddbc6b0133385b942d0ff387c3c173e163f0b9f85c141a9af098ca16c32741526f67548168217418ba1ec304298325c2e0a0ca906a6b60d42cc2dd090ef1b92d3205b8bcd0b82835341952e7cd040083275ecea098104d4836a417520a670fcb8315c121e0b8f69ba79f37b06a166104bbb74243bc608671160aaf3419bead8cd5e6f7d34196ea4ccc5e6e0f342f4e0c5705eb834dc2d6e17050654a8333079badcd6e84859842e0a0ca906a6b60d35b9b0c95054e85a4c3bc60da56d6685f0c3f860d53054b832dc2c9e0cdf059f82bfc3eba) (ReplayFast.packedGroup 2 0xba5068785e7c16be0adf638c8b27b1b5b96ad0af385b5c1a1e179f056f832a41a9ad8350b30a66b568ea16ceccd6c7fc42d26f6754b5687924174a0a6504b28579c17ce16d704eb8343c2e1e179f0fcf82d7c15be16df04c48254d9b1a172d6374ad0332d5bfaad0fc78793c2e0a0ca97ba67eab618021ff14e16829043c821fe10f08824441622)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x179f05af82b7d671a0cf553d685b3c3d4a1e76d3d6c32552d5a17596dd6836943ceddbadcb568277c2ffa96ad0f3b82eb52d5a15e70b6b8343c2f3e0adf4a68835352d5a) (ReplayFast.packedGroup 0 0xb82a36b4104a0ca9064aa5ab4174a15e70b6b8343c2e1e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 65, 78, 86, 93, 97, 106, 108, 113, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h65, h78, h86, h93, h97, h106, h108, h113, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
