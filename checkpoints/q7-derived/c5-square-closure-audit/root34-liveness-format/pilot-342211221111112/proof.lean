import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
  (∀ z ∈ ([(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1


namespace Packed34Bank.R2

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
  (∀ z ∈ ([(12,true,true),(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,true,false),(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R2


namespace Packed34Bank.R3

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
  (∀ z ∈ ([(60,true,true),(12,true,true),(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,true,false),(12,true,true),(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R3


namespace Packed34Bank.R4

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
  (∀ z ∈ ([(23,false,true),(60,true,true),(12,true,true),(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(23,false,false),(60,true,true),(12,true,true),(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R3.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R4


namespace Packed34Bank.R5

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
  (∀ z ∈ ([(11,false,true),(23,false,false),(60,true,true),(12,true,true),(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,false,false),(23,false,false),(60,true,true),(12,true,true),(31,true,true),(31,false,true),(3,false,false),(35,false,true),(22,false,true),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R4.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R5

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 2)) (.fork (leaf 130) (.fork (leaf 469803011) (leaf 738238467)))) (.fork (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851))) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727))) (.fork (leaf 43432789811215) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 1187857) (leaf 9346855575561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 114909770817679)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 88520954929301) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 126945623585576177102004386)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 31338833174565) (.fork (leaf 22542605918217) (leaf 57727112241189)))) (.fork (.fork (leaf 31338833174537) (.fork (leaf 57728185999397) (leaf 57728185999369))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 1417261)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067))) (.fork (leaf 61027123585063) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 31339638464533)) (.fork (leaf 64325255864357) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 134702322573461)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508503) (leaf 34638307581975))) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 46734412128261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 43435608825863) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 1646665) (leaf 57730333745223))) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57729259970569)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 128107132035271) (leaf 128107668906181))) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61029271330831)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 64327672078421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 139103053652125) (leaf 143871470702081848601379020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018385) (.fork (leaf 53332690018337) (leaf 53332555800609)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 130307497500845) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 151125025714356761367576756)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511223)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 2039929)) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528440164409)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))))) (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4210951) (leaf 4260103)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4227385)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4309327) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4325757))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4440499)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4555191) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4440565)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 98967321215016) (leaf 100066832859176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13691805772))) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 40134926082057) (leaf 23641312026627))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 25840603766799) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 88520417992845)) (.fork (leaf 98416693764227) (.fork (leaf 15944596496389) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 99516339626117) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 14698143899) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 57727112224777) (leaf 128104447402149))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 59927477723149) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 91276186993368266130636814) (leaf 105015105904783)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 33538661720085) (leaf 134702859460787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 54431396159491)) (.fork (leaf 42336097181701) (.fork (leaf 1630279) (leaf 98530627489893313900199942)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 99135754491495030974873608) (leaf 130306155323589))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 113813078204559) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400518164)) (.fork (leaf 135804116164807) (.fork (leaf 142057860602720521998090390) (leaf 53332690051153)))) (.fork (.fork (leaf 53332555735073) (.fork (leaf 6644326435) (leaf 146289027247455171178430628))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 146893563953245979992965286)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 62129856946257)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913489) (leaf 62129856913457)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 68727597867109) (leaf 66528305913909))) (.fork (leaf 139104664461493) (.fork (leaf 69827109511271) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 141303956283609)) (.fork (leaf 140204578889919) (.fork (leaf 4309257) (leaf 4292877)))) (.fork (.fork (leaf 4292879) (.fork (leaf 4342041) (leaf 4309287))) (.fork (leaf 4292911) (.fork (leaf 4325687) (leaf 4292925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4309321)) (.fork (leaf 4309323) (.fork (leaf 4292959) (leaf 4358521)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4407703) (leaf 4424093))) (.fork (leaf 4424101) (.fork (leaf 4506083) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11543085067)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 13690830859) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 11543085075) (leaf 13690830867)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13825065027) (leaf 122))) (.fork (leaf 26) (.fork (leaf 64) (leaf 192))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 18 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x0).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 72 ||| neg 87 ||| neg 88 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 72 ||| neg 87 ||| neg 88 ||| neg 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 72 ||| neg 87 ||| neg 88 ||| neg 96)) (b72 : f 72 = true) (b87 : f 87 = true) (b88 : f 88 = true) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [145, 175, 177, 193] := by
    by_contra hno
    have : (neg 72 ||| neg 87 ||| neg 88 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 145 : Nat) ||| 2 ^ 175 ||| 2 ^ 177 ||| 2 ^ 193).testBit k = false
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h177 : (2 ^ 177 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h145, h175, h177, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 177/2=88 by decide, show 177%2=1 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem Packed34Bank.L0Proof : Packed34Bank.R4.H1 := by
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (23, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 23 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b72 b87 b88 b96


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x18b808ba085d002e0fce83e76079c1b9d05ce80e70767706ce02ce8267403383d3b074e034e86a741538053bc3938193a049d044e004ec3e381e3a071d0d8e058ee031c1d1d068e814702476011c1e1d070e818706877c1438043a1c1d060e020ec1038003a1fed07f603f6e1bec0bed01f6877b037b605ec19ed04f6807b07bb783bb01bb435da0aec02ed873b033b409da08ec00edc3ed81eda076d0db605b6c06d83ada0d6d02b604b6fc02d83cda0e6d03360d36829b6026c1c6d0636811b021b700360fd683eb40f58375b05d601d6876b41b580b5bc1358035a1ead07560356c3558155a02ad0e560656e04ac08ad005687cb03cb6072c1b2d059680cb074b7c1a580a5a092d00960f16c1c580c5a1a2d05160116e1c2c0c2d0216820b000b61fcc0fcd03e686f302f3780f3077341b9a05cc19cd8273007343d9a0ecc06cdc3598159a02cd0e660666c0998119a00cd0fa607a6fe074c1b4d05a680d3075341a9b02a604a6805343c981c9b819306934149a024c1c4d831301134109a004c1f8de0f8c078d0dc682e300e361d8c0d8d02c68263006370f46074681a343518151b01460e46832340918111be008c1f0d078681c306c360b0c030d0e8683430143704860086878341c180c1b0d060506808343818181bc0818101a000d0ffa07fac0fe837ea0bf501fa0efae0df405f50cfa827d007d61ef40ef5037a86bd02bd7e02f41cf5067a813d023d600f41f7507ba81dd06dd705ba01ba875d41ae80aeb04ba00ba879d41ce80cebc34e814ea02750e3a063ac08e810ea00750fda07dae07b41bb505da80ed076d60db405b504da806d07ad7c1d680d6a1ab5055a015ac3968196a04b5045a005ae1f340f35039a86cd02cd603341d35069a814d024d7804d078d41c6a06341a35828d008d4386a0c340435c1068006a1fd507ea03eac37a817aa03d50eea06eaff02ea0cea8275403a83daa0ed581b506b5415aa02d41cd5c19a809aa08d5006a0faac1ea80eaa1b5505aa01aaf0eaa06aa8155412a802ab0f2a072a8195434a814ab80950715418aa04540855801507e541f2a07941b95f05ca01ca876541b280b2b04ca00ca87a541d280d2b86a502a54052a1c940c95812502254012a1f140f15e07141b15058a80c5074560d140515048a804507857070a030a868541428042b0e0a060a810541028002bf0ff207f281f9437c817ca03e58779037940bca19e409e5c03c83dca0ee503720d72c15c805ca1ce506720272f0472007287d941ec80ecb0db205b280d943ac81acb81590259402ca1e640e6581990699414ca02641c65f063202328219400c83f4b07d203d286e941748074b8769036940b4a09a401a587a903a940d4a1aa40aa5e02a41ca5065281290229600a41f25079281c906c9705920192874941a480a4b04920092878941c480c4bf868902894044a1c240c250212c1048004a1fc507e203e2e1bc40bc501e287710371605c409c500e287b103b1781b106b14158a02c41cc5833101314118a00c41f45c1e880e8a1b4505a201a2c3a881a8a054504a200a2f8791039140c8a1a440a45809107114188a04440845c00883f0a0f8503c20dc2c1708070a1d8506c202c2f04c200c287a141d080d0b0d42054280a143908190b812102214010a1f040f0581c106c14160a03041d05f834101414120a01041e05838101814340a0a040205c3808180a040504020002c3ff01ff207f90dfc05fcf01fc0efc837e40bf033f304fc00fc87be41df00df386be02be405f21cf80cf9813e023e401f21f780f79f03bc0dbc82de406f03af306bc02bc825e402f03cf3839e019e434f20a780279871e031e408f208780079e1fb80fb903dc86ee02ee603b81db906dc816e026e700dc0f5c83ae40d703573055c015c872e419700973fe08b800b90f9c83ce01ce43673059c019c874e41a700a73824e004e43c720e380639868e028e404721c380c39e04380839001c87f603f6607d81bd905ec80f60776706ec02ec8676413b003b30f6c076c81b6435b015b3e02d81cd9066c81360236600d81f5907ac81d606d6705ac01ac875641ab00ab304ac00ac879641cb00cb3c34b014b202590e2c062cc08b010b200590fcc07cce07981b9905cc80e6076660d98059904cc806607a67e0e9806990d4c82a600a643933064c024c8226401303e3383c601c6436320b1803198746034640a3209180119e1e180e19030c86860286602181c19060c810602067000c0ff483fa40fd037d305f401f4877a41bd00bd3e19e809e900f487ba03ba606e81ae9057480ba073a706740274823a401d03ed307b403b486da416d006d3c3ad01ad2056904b400b4c3cd01cd206690d340534e02681c690634811a021a600681fa907d481ea06ea7f05d401d4876a41b500b5209a9806a07aa41d5206a81aa9c155005521ca906540254c115001521f2907940394f0d94059480ca43a501a5302940494804a43c501c53818a068a4145202281c29830a010a4105200281fc9f07e403e486f24179007930ee406e48172433901393807207b241d9206c81ac982b200b2439920cc804c9e08c800c90fa483d201d261b480b4901a487520352702a404a4805243c901c9303240d248292404903893f062402248212400903f1307c403c486e24171007138762036240b120988018987a203a240d121a880a89e02881c89064481220222600881f09078481c206c2705840184874241a100a1304840084878241c100c13e1a080a09010487020302604080809000487fc03fc703f80df882fc407e03be306f802f8867c413e003e3c3de01de206f10d780578c05e039e20cf102780478e00f01f7107b881dc06dc60b7003710eb8835c015c7f825c005c43ce20e7006710d38c14e004e21c7106380238e087000710fd883ec01ec61bb00bb101d8876c036c7816c026c403621eb00eb181ac06ac4156202b01cb1c1960096208b100580f98c1e600e621b3105980198f874c034c40a6209300131878c038c40c621a300a31c046038620c3102180418c00603fa20fd103e80de8f05e801e8877441ba00ba30ce804e8807443da01da381b406b4415a202d01cd183340134411a200d01f51f83d401d4436a20b5003518754035440aa209500151c3ca01ca206510d280528c04a038a20c5102280428f00280fc883e440f20372305c801c8876441b200b238264006443d220e90069186a402a4405221c900c91f02480448802443e201e2303880d8882c4406203a23834401444122201101e1183840184434220a100211e1c100c1102088204000461fe00fe103f086f802f8701f00ef0837840bc033c304f000f087b841dc00dc3f86b802b8405c21ce00ce10270c11c001c21f6107b003b0e1b600b6101b08758035860560096100b087980398781980698414c202601c6183180118410c200601fa1c1f400f421ba105d001d0c3b401b4205a104d000d0f87a803a840d421aa00aa180a807284194204a008a1c01403e420f2103900d90c164006421d2106900290f04900090878841c400c430d100510808843840184381080208400421fc00fc181f006f04178203c01dc1f837001704138201c01ec183b001b0435820ac002c1c3980198204c104600060c3e801e8207410da005a0f01a00ea0835040a80128300a00f20839040c80348382900090438820c4004418210001043f020f800781f0dc005c080e043b001b0302c004c0806043d001d0381a006a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f000700818043400140301000e008300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab0bdd831ec3df61f6b04bd878ec2e061df1063a87a4c13da16ed067e87df4165a34698f8e85e7248d316c90438831c4721216910f638271c1b4e0d310534823443ea21fdf18648307a5b530bfd054d87a6c16560cab0f7d87c1c2ea61f531a5485c0c2c261e130fef8307c7953171d1654c334418e134a98f49830fc71530b1d1454c5cc410e130a98bfe8268c4c52212904e187e0a4e530801054c831d41876163b0595832ac1a561e9b0bfc8a4a63ec209e106c0484a62ffa26290fc182b0c785126298beb8af443f8e1ecd0be38e422785317fd0fc187b0c2d863f489c14c300416420861043885c74163a1fdf061f8ef2673921df9054d87a6c16560cab0f7d87c1c622139c984008ab2462221efb05fd82cac3d560a9b0b558e32255930801058387c1c16560cab069587a6c71930d81066085fe261930b131c3888d027e9316c912248231c158e1ec7066385b1c138e1f27040b8599c1b4e17791a2487b3410e20c710698829a419d208d10fa887ba43fbe0c1f0bd28d22268931e890664491261802390905a085c743d9a1fdf1d448331c3d4e3d89060f82c4c731227509ec4c8e84184e235104e385b9a73133c710fac85a7c43131ff1056483484114e16c704134ea263e4e0ce7056488d443fe20c1f1a44c5a7c16261f5913a84a2261bc63bf09844c2cac3ef520899178834127e130b2b055587bec110e31109d84c322419912b09861c820e446131f8304bc82d025a131e3b0fa982aac110d39098600821c418e2086105a082d4478e20c1e9304c2d04741308c70f638331c138e1e37065b8d0267ee21ff29204c30042ffa33f10fc18298413ae2ff19748833226fe316790f3c8cfc277e30c79053c8cfc6180217fd117885f741a0a2bd10fc1828e43f860b41046387b1c198e09c70f1b832dc65e33f71040548bc62fba29309e78c23841bc20d809a78cfdc419e924f184438e3c618ea0aab0f1d4c3c614d20d311ec84fdc61816092b13b84ddc676020bd693b8c78ac3c953b718bfe87e0c79623d7091b8c331c2c4d3d718b6485ff43f0635b106eb82f5c3c6216c704e3836c413ce0da70fa8826144b2132718f2f85acc3cc93c718b4885d446d623e109238c2c1c3ea5387195a887a1250e30839061c8c6c240e31f8304e382f5a5f6316c90b138789c198e16c70f5382b9c14d209d506c24d6c6180217fd0bec87f6463630b410fc185f1c3f8e17d69b58c7f7c2e0e0b130f958216c3d0922b18fc18f2c62c4e2cb186638275a696316c906d8827143ea230b18b9a829a241630a010f284fcc6124e0c709798c7cf42e2537318b8189cc616561efa9d98c7cac3eb52b31869582cac2f5523318bac85f64183e0a850b4282c4c3ca129319e488bb4262630c79040085ff45da22bd1068285d6414f208790fc18797c3fb20c39060f85a7c178a0a850b428379416260d250b608794277a33c8115e8c30042d9209d705eb85f5c198e09c70fe38589c3e4e0da70be38a3425da30c010b648799c1ace0b6706638271c178e08c70f538249c154e28d185a0833241592082119284bd463cce09049ba8c331c3ccd27518b4287d4c56a3085b0f9585c1a46a30b5106d885d142f093551860085b2413ae0bd70beb8331c138e1fc70b1387c9c1b4e17c714504c94617e237209128c30042ffa1f2704538329c198e16c704e38231c3d4e09d704138249c16821f830f6188e82472316a30fc14f6462d921ea70f738964614d2173506624a6462d120cc898c8c2cac19b5219185648275c5d230cc70f934da46198e1ee69348c300471220b41063c8924479231e6711208d246198e1ea69248c378c12093891966085c74163a1fdf061f8c444160e0b2b066d8a84256230a790fc14cc4613ae0bd706638271c3e4e0da71c88c332452231f0905344c44660c20bfc9088c7a4c2e053e1185a885d44183e1fdf05e288d02542317fd046385f1c198e1fc70f938799c2fae0cc918b0830241a0a0905053c821e453421f830f2f837941872169e96f0c5ff42d12178d066487c9c114e0aa7066385b1c178e09d7044b82d9c3d2e3161068288084179a171d041187c3251c30c010b138249c56020cc704e38231c13ae0ca706b38c58419920ac904828588414c20b4094b0c25e43f0531618bfe8278c15c61f829730c347459013661963085d4a4cc30b070ba94e986103a0c1d050e830fc59021fde9630c2ff43e9a174d060682c8c2e0530618ba987d4c3d2616130b814de8618f2090493d0c331c118d3ba185fe8318c3cc6170291d0c5b2416a20d2106d882fc473430d3105344a686167208790b328797a7d430c010b648799c1ace0b6706638271c178e08c70f538249c154e22411450c332415920b4105f882d446e430a690f0c836c2764316c71590c209c1a413321841e830f413f93d218b8587c2c2e51352186008a88415920ca705538271c178e09270f4b831c414421fcc9510c300410421e211e10c31c443821fcc9a10c5b2418e208710468858c414d1202186008d70419920ca705538271c178e09270f4b821c418c217cc9ae0c30043f42166114e0c21c42f9a21c184938fb06138e16969760c5ff42dc608e30fc14eb06180216270f93821c43f420cc89660c231c3d8e0cc704e38589c3e4e0da71fa0c3324159237418b64831c410e20ce90f0c829a246830a1d058987d4a5a83171d068687f324a830c010bfe8ae04198e08c70f538275c1682224106828a9063dc60ce30fc148906180216c906b382d9c138e0bc7049382a9c19920ac90fd087c241b620ce905344ae0618021f270f33833241a0a0c050671829847d020b4098c0c2a9c43030bc705b34fa062ffa08c70be38331c3f8e1e670beb8341479031ee30fc14b206180216c90438831c412620b311040c5d4411a22f0185a0829a43d8e3b0184e38369a560317fd0b138249c198e09c704eb8359c1a0a0c0504d18278c3f053e018bfe8302c17c6081305c287c7a54030c010b6487c4411220db09600c307c163e17289200c20041a5615eb06c085afc2e51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3d1bba87d4c71ea28950682877ba71eb1efb0afd82cac1956081b05f58f5d26eeb0b070b8382cac3e5615eb060d8f5d648ea17290528823a24aeb0c010410858842f09317585e285f143e3e1def1b3ac5f641a09267585fe8264c172632758b81889d6191615fb06558311a68eb0a450b82491d611320c990b944a1d62bd60beb0ff582cac19561eab0583857ec2c8e23b499dac5c144ea123b585fe87d4c2ea61e1306898e6d62e06169306454c6d63e0e0cab0f4d4fad616560a9b0ffc4dad612aa1f591e9a831d2556b0c010b6488194144a0adf104a8317c1bca3e35049082884764a0d050bbc85b14158a0a75068c827a414d13d35861d858ec16560cab0f7d87a6c512a1df8909ace9943e0d3e3585e687f34103a1e8d067f85c741afe283505e285f143e3e1def0bec8f3a2506b32d5044c83264176a17290af582fac2fd60b2b065582aac3f360b070afd85e6c622228950ef7834142fb217590f8f82c4c188a17050b424cb56100216c91bca891541a42175906d887b4468aa17d90f8f8255416260c450698829a42cd22e550595834ac2bd61e1b06c085ca43faa087d0484858625cab1f9b061d85a1418ea17050fea85e6c2e520aab0bf54d1562ef20ac4922ac5b241aa21eb1053485c6414ba08b30bf94de5618020bd5053a8fa5418420d051f00877bc12aa1f591c72831d4632b289510cac9cc418753e958690836c43f0a09390fa282412552b09fd043e85ca2452b095106584f25616561f2b06cd8216c712b170505424a25617fa16631b3c48256180216c90b128845414420c2105e687f34134a1775053a87ba414d21eb10b8c829743fe52115840082ff476ca1fcd0690820742eb208390b1c877bc3e3e17c505f285c74163a0d7f067f82c4c71ca166306b182d8c2e062c05130287bec13f61dfb05fd82cac3e560aab0f5582a6c160e098705ad85aac2bf20b530fe2836043e420d931272c5acc1ac938e584008dd1446820d810f83832e419561e9b0efc4ed962d923b25044e8999478c93d658f9587aea5acb172904e8836024acb0a7305ae4e5963d1a0cff1732827f42f7a2a649732c7dec7e120afa9332c5b5413d13a65865582e1a54cb0a7306ae4c99615560afa9132c32ac19f53c659a90836c414d208cd12524e1963bf208a10ffc4c19613aa1f849032c5b247b4a0a691c528309414e61ff304ba82b92474b177504054f6961a6a29a50612829cc15c939a5869887b12534b0c010b648e29414d20d351552828846a4a1fcc9552ccc94113a3521046685b241b6224a5858c82572714b0b7d0b6a8354413d23b250fe685c741b79272584ba8202a764b0b7d0586836f2664b0d21053982b94154a17f29a92c7ac43d8925258fe68e496198e0c969492c30042d9217fd06058274c1ba617d30b2f87b7c584a0cc913bc82b22584b0c010f938229c2d4e0cc70b6387f1c118e0c170b9b82d0417e61ff10bba82e92478b1e9d04744f7166ee22ec096e2c5f1c6b8b1fc70beb8bb02738b17f105344a71616520d9505ca85e543f2a0d770bbb82e3c3f1e0d2f0b978277c1bbe093f059f85cfc17920b0b133c8de14728a29b89ba2c34ac2d560b2b0f5582c1c17f631109ea2c331c4a892d458600882042d91254584eb8bb02728b1e311d2282b34428b16890664825843e4e0cc705134e916180217fd1d60821c4198e092704eb8271c3f060ca70b4b87b0c1992166104e64de166b0a2e8493c2c7e0c770b0c0b1fb88202c3fe60b330fd98792a6b0b29910f938331c144e1e310b4485e3412c12e85860085ff452622bd1048287e0c3ede08430be28bbe45ff20b410ba08d484103a171d058e87f7c187e2bd90f2f8b0144c0a16650f328302419663905866487c9c2d4e0cc70fe387cdc2e6e34089302c2ff415b624990f958598c13f617029602c200417fa0ab9065c85c0c1b02200585fd8ffe63d5616aa97fcc231c3d8e0cc704e387c9c192e1e37065b833242ffa3a091fb88202c2f86165d05e64fbe614560a52977cc300417ca08150f2f85a7c71f20b410f638cde469f309c7065b8fdc271f31ff119ec82b2261f317fd0be38cde43f8e17d70fc149de611123b798bf887fc45e01337986058231c3d8e3a0906638271c3f661e37065b8792c1666080a973ccd24414d1367986b185c0a4cf30b3918dc8a6e42ffa288915e887dbc3f0617c5139c82f94102a1e5f0b4f8f6e43e4e16a7066387f1c3e6e17371a5c4f6e618020cc9056487d943fe2260894dccaf445d8131b9860085ff414c20cc90f9385a9c198e1fc704eb87cdc2e6e1f831a5cca2243ede17c5139c820542d3e2ec11fb887ccc10152739860082ff42ffa34d904318598c1ac60b630b81827ec3e560adb04c385f7459b23bd905308798419921f27055385a9c198e0bc70fe38275c3e6e1e970b9b8ff663f063f7105e685f0c10153bd9936c8af6661d233d98f9385a9c198e1fc70f9b85cdc7ee20a730ff94c7662d920cc905648222417e20a68936cc797c2ef216650533830245fe13cd98f938332259b30b7919384d3664e5236590b138249c198e09c7046387a9c194e0ddd060085b2419920ac9053082d0417e225598644829a272b30bfd058988d044ea20b07066c8dcc26cb30801060085b242ffa3a611c148c2a45b5217f90efc833042eb22f190f8187e8c7d32087106388e424118e1ec706638271c3e2e0c9706d38373414421f0d04688e6827d3308010b8e82c743fbe0c3f1ce487c844932166505bc8797a69330b2b05834926619b60adb059587cac160e09fb18884bc6610020c010bfe891a42e3a0b1d0fef830fc7392172106508fda4183e0ddd15e887e0c5fd20b41046382b1c3d8e0cc70b638271c3e4e1e370b33832dc199217791fb887d943fe52fe98b6485ff416a2170d06d8834c479d20cc9056482fc414d21ea705d38331c3f8e0c970f1b8ea24156e0bcd06e18fdc42cba1df29e74c7c9c114e0cc70b6387a9c104e23a09874c7a241bba0cc89fb4c2ff4468230c90fac83364160e1707044382cac3e56) (ReplayFast.packedGroup 6 0xadf1b318a58c3c220a010b084a58e3f1208490bf282d94196a08e89b31c200468c60d810bcc8a4c43de20d050bac87f0268c70b210bd0830242f322c8c9831c21e4126a09051dc182b126f4715eb0f0d82cec2f761efb0fc38ec8c16a617070f958306c3d7622a3064582af413fa1dfd0bd6821f42e5208d511e248a8e10020bfd0fde857f413fa09ed052685af43c4617290b1a858641b420a8c9d91c2ff4188609130b818322c3c461fbd04f64948e2ec20d809c91c2ff43d260d930f2985c0c19161643055e85eb2744708010bd5825ac2d760ab10508832844f8609fd055e87cb419160aed04238df0e3e561fba93e1c2ff410fa0d6d0b9482fac3fd60cab0f55857ec2c8e170306458590c157a1eac9761ca30c3f7a087d0b94857ac3fd60b2b0f5582c1c2c8e24c385a98e30e12260c8a9461c27f42d5a1f2d05a987bb46e872c83058349d0e3f0e0c470595832ac12d608ab151e82ac26a871f550b424950e2e5239438b1a830aa5287172913418235454861dfc9721cae0c17f93643865e85ca24c870a131d21c28cc15952a4385fe8794c15960b73052187d8a6887080106e882f447659284386c9823b419161ebd04fe4be0e18f216c504828ee0e6ea21ee695c1c5bb416a61e23062185c0a5b070bfd0ba987d4c3d260d931f3e4c60e2d920d99067482b225d071dfd06b4825224d0715eb0fc38e5342e51328395be87a541bba24829641c2cac2f75348392ac83322490717990ba88234476060cc70f938332475820c8916a24ec0e180216c9046387a9c16820a690b1887c2472070cc906538271c124e08709f01c30042d920c970f4b8331c178e08c70f5382a9c72220b409a01cc9f448070d2b045585aac16560cab0f5582c1c188e0bfb11da4eff618020b0d041088ff63f9a0ac916fec7a5c178e0aa692fec2b7469f939fd859582aac15f621fd856e8e8b44dfa1dfc9b7ec8c742e5126fd845e8ebf64cfa15fc957ec355411d132fd864b89e8416813cfd856e8f0f259fb0af104744d3f6745a1dfd0afe822f461fb087d0fde8fdf62e520c8b0ff587aac2c8d3b7d94948200256fb39dd1bae87a546cf93d7d8fa0836025afb16c90b34832f414d21dfd0f0c87d7419913e7d8b818284c1915367d975e8e1f24cfb15eb0fc38a9f6685a1728993ec200416c216e106c04b1f63f2e16c7054b491f652220b409c3ec30043e62179906388789c731a16c7059082e0415ce1f97056b829b4645a173d0f8f88174599a0cfb0b08832ac10d52ebd840082df415ba3c3d171e87dec165615eb1c9e831c43c4e398d0b6382c8415ce1f97056b8360414da322d04f085cf4177a1f1f0ef7859a47ada17289c9ecdeb4529a0a6d0f538331c2f2d2e3d97a68cf742f2e3a3d9a488a532547b08010570835841b013c3d8695822ac16560cab0fbd82fac188e3a2d0efe857f4585a172893eec7a641b320a6895eec7f2c18e933dd97a687e5c2d8e1e2706384d776117a25dd8be58322a73bb1f19123a857ac17d61feb0595832ac3d560b070afd8591c18e21e270b6382b9c3f2e0ad7191687c7c476a08630f4a8b6b26ebb0c010b6482df44d5a0c6d053682c342e7a3f1d1fce8279440ba1f7b0595857ac2e52166905de8335c15ae0cc70b638231c3d4e1e2705a0829a46f5a163105d8481764f3a1dfc9fcec7a546f392f9d866e877f26f3b339d16d649e763eba319d06638e672673b16cd18ce8331c733a32ed12cec378c3bdd399d84fe85ef44539319d8b6482df43e4e269c974ec5ca415e20948934ec335c177a0d990b7482b22453b0c0104638595c16ae0b41044e8a2762d12178d04ae482762d8e08a69f8ec37a469da1f1f0f4a8dfb4743a291d0ef748c7610020add04a4879242de20a0906c04a4761bc62dac988ec5e141a0a3e1d857385b1c12cd361d8be68beb417d93a1d8b648cbb4102a0c5f056a87e1419ce0ae7066385b1c3d4e08a7053483664695937ed8600877f413fa1f5d0bde821f468da0cff0666857b418ae0a570b638271c158e1e570fab82d04113a168904ae4cbb63ef60b2b0f7d8a254465934ed9bd68ddb4629a0cff043e827f4599a16950ef74ddb67ada1def1666827f410fa314d067f4f5b6629a0c71067f8249c731a087d04e3827f41ace1f7b057d82cac15561efb0fc38221c476a08631bd04d1b613fa17bd043e833fc3d1a15ed0be68beb6724a08569bd6c2df41732294d05de87a9c198e0cd69ed6c359c12092dad8bee85e644b5b202119464e6b63ef60afb18d6c2cac15561efb0fc38221c476926ad8bcb87e5c198e16c70f538789c529a0c709a56c205418be17dd1456c5fc4159130ad8f0c83322415b0c010682824141072167905a04ecb62e521e9106c04ccb6197a08e89196c2ff419f60afb065582aac3d3608870bfc87fe43ea617530b91898b6168617029d16c2b74197a1dfc9916c2df414da306505de4b0b6117a342d863e8322a485b176b19e64e0b610021efb0afd82fec16560cab0f55825ac17d616ab19e6c2ac42d62099105c88b5926b9b080105fe834ac3df61f8711da87c1c19561e9b0ffc85fe411b20cd906c085ae42e052ccd8fbd82bec16560aab0f7d87e1c110e3f4d944a88ed25e9b0a6d0b9e89d3615ba1dfc9da6c2074183a0a1d067f8c5341afd2d4d85a0824c41b1a0bec9ca6c7af41915294d9a2685b22629b16c91c26824c41b1a0bed042b8315c198e16c70b138269c5902344d84cc82e6414d1384d860085b24731a2c8104cc82e645a8a0a690f538369c198e09c70bcb87b1c18da0b0d05a04e636180216270f138331c2d8e08c70fcb82d04161a175106364ca3618022cc11a9082d02591b0c01066487c9c114e0ca7055385a9c198e16c704e382f1c3f8e08c70f5387e9c14ce1ee705f38285c2cae0b57041385e9c18ce0ae7060b87e5c15ae1637049382d9c3d2e173705a085d0462ea37f5040e828741afe2ff5858687f326feb0c010b6482df4556a08f10ff88208417e216210f10895d418be0a6905de859b43e3e0de906bf825541626))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9706d882f3416a21f0c98c3c5b1c2ead21879eb2823ea7d0f0b411743c231c6d0f1ec70be38331c138e1fc70f1b8f21e196e17d718434d21e77421edd0f7d8c2243bf930878bfe8302c74123f71043985ecc10162b078fc18cc1e16661e4a9183c2004180216c905fe85ff41816392b0efe8c92c3eba1f8704238311c148e1647059587cac19560aab0f55825ac103616bb0f3d82c1c150e1e6b0f2d82b6c11560a7b0afd85e6c3fd60b530f8e8ee84512a172906098310c162609130b3485c0c160a0c2304918588c6a56200b059082a8474b60d590b2a83244102632bb0af78323c15de17ef06b787a546776317b06638589c3c6e31bb1ddd4c5ee2d920c0b0b2987a9c3f4e0a670f73830dc3e6e0a6914a68fdc42e6a0db10b8c8249c1b1209c70bbc834dc138a3ef90ff94eeee2c4e0ce71b2d4ceee1802169105a88e02c1682280b1d04829cc2edd31bb8bfe826141b6208f514a68202c1b4e1fc310384caee180216c90b4a8e8ec12820b710bb887dc42f520a8f05e78bcee7676373b866387c9c11913b3b8bfe8302c16ae09d70f9b835743f063f710bd987f643c960d05059982d9c1016263b85e382cda74770c010bfe8976c2bea1df506df8787c179a0c970b4b8265c198e09c70fe387a9c124e176714a683414130a0db09eedc2d04529a0b5106d84976e69b639db860085ff4181609d306e98327c2fe61e37059b8331c178e08c705b38b36e6cea0b409a6dc30042ffa3d5b0f8287d9c11ce0cc704e38799c3d8e0bd706828cd6e16820a390fc14f56e180235b106828fa045602096705a085b1c16a20ae71b2dc211416ea0db09d2dc5ff41816236b0bf18abac2d2a2d9b194d830042ffa3b1b0520829dc121e179915008589c56020cc70fec8f66e13ae1f8296cdc30042ffa0c0b0b29857d43bea17f505e68325c198e0b57061b8fbe43cb9329b860085b241816165305b885dc43ee21799056487c9c198e0b57061b8fbe41ab93b1b860085ff462361e5904ac87cbc3f5e391a928dc331c3c6d391b86828dd447b21311b86008302c2ca627eb180d82d44168208c705638331c2d8e1e67051b8341414a60d8b1ad84c06e2ffa0c0b19f58274c6b62311c93f5c5c7c143e0c9f13954cfae18020c0b0b298e44c198e08c70f53830dc16820a530bec8362c1716178b15808beaa55d708ef0af7831dc191e17ef0fe787a542f322bd90bb78a02c7016169106d88589c198e0a670bbc8f64246d73b2b1bd5823bc2bde0c77064782bbc2fde1fcf06b787a54180239ab0bb7824d414e61ec51d0487b9c13ce0b41066385b1c16a2162704d38beae529a0db09bd5c5a545b5630631cd58363c125e097712d54b6ae60c639ab05af496ae615639ab94058e02c2d220aad0f34831743fa60d3306f282d9417aa1ec50f738331c2c4e1e371c55c36c411ea080a9855cc18c12be0cdf183187b7c4e57179919f84ecae2ffa0d8305c18303c2d9e362b0ef74d4ae10020dd119e54e4ae3ef60afb059582aac3f0e088712614d8ae100225f31fa58374417a239cb0fde82db46b96324b0fc38311c2c8e0b2b065587aac12d616bb045587fac67970d811a21826b4158216b09ae5c2af42d7a3f7c9ce5c2ff413fa16bd0b94857ac3bd60beb059587cac19560807058387eec2bf60b531dd08310c2e5a1f630f11833b27e972d8b0f9e8c92a6e970bfd1ea58788c42960ced1be1877aa7a970bfd0b8187d8c13f609730f9585d1c1855214b85fe8788c2c4623f30615821ec15561f469925c27f43bfa1fbd043e82db41916091305a982c1c2e0e0b2b0f95857ac3d7609470b9487ab4471708d51ec5c5a7415952d8b84008300417fa1f8704238311c148e1647059587cac19560aab0f558206c2d760b070f358796c15b61fbb0455857ec2f361feb05a98310c162617030f8f82c142d2a09230f118588c47e609fd0efe821f416da1729100582c8415423063056f8a02c701616911ed982d042fb2311c9c05c8f141359280b84da832d416c9200b840083604106208510f22826b4196a0bc1047448fce2d7a172d0b948306419d925f384008300417fa1e9306c98794c11da176d04fe82af42d7a0c8b0fc38311c2c8e0b2b065587aac2d7608ab0afd87fac2e0617290b2185f442d2a0dad06c085a442e820c510f8f8f6cc5f060b4098b9c2ff414c609630b8187bec13f615fb059587cac19561f7b058387eec188e207306c98794c5a65207385a98244c19161fbd04fe85cb42bfa0a4d067648ece185a0cec9ed9c231c158e0cc70b638339c13ce31b38fc2829d43d893eb3845e8322a5d67171d19414dace76460b529359ce34c3d260d930f298b4cc64661f3d1a59c27f410fa0d6d05d685aec3d760dbb059587cac155615eb0fc38301c1a8e294306454b4ce17fa09630b8187bec2bf60b2b065585aec188e0c8b055e877f42c9a29d29919caf4c3df615fb0595832ac2d7608070f238311c19160abd04fe877f44f860b6915214af4e17fa17030b218290c43a635d3859585aec3e7a29d384fe835b43d5921d38af587e1c19160abd04fe821f41ada17290f5682da41b760acb1269c2aac1a8d38d385fe8844c2d222ec3146182da414a216690bb4821443f7a1f1f0efe87d7478a60c8b048982d4c160e1707059587cac3df6094705658290c2e060a6313c94f14e3f0e0847062382cac3e560cab058387eec2bf60b5304568b90a4f2708010b6482ff412260b53058385c1c3e0e0b2b0f95832ac1a560dab066d87bec128e086b05038360477420acb0fe98290c2d2a1f6304918788c2c463063056f8d18c3c221f210bf282d9417aa3913066387a9c3dce39a505344e44e19ce1e3711d287e1242270bfd1bd182cac135617ab040d82c1c16a60c4304898978c19161fbd04fe85af42e5a1eed0fdd821ec3e560aab0ef5827ec3e8e17290b81858d46bc7162306154978e10020bfd04238311c2c8e1f2b065587aac17560adb0fdd822ac2bf61feb172185c0c2e5a0d2d05318248c3c4616230b4a827f43bfa087d0fae85ca460c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dfd0bde821f43eba17290b34823544e2e0acb0b9a87f4c455e0cc70b13878dc1b62080b05a88fdc460ee08b704c485b1c10ce1718984fca47c3df615fb0595832ac2d761f7b0f238311c19160abd04fe8a74c3bfa238b13e14a47e17fa28950b81857bc11de164305218a5345fde281f059585aec160e1f3d132b4907e3f06381f9fb88935a503f1f8710e98322c157a34b297f7c302c3ef608fb057d82cac3e560aab0fc387aec128e088706458e48c12960abd0b488f85c1b621e550b138349c198e0bc70f9b85c5c7d2d34ef8f7d827ec2bf60b2b0f95832ac160e091b0b9d87eec17d60c471a5782d4a46df16c905fe83114665e1efb04fd857ec16561f2b065587dec2c0e0b070f358246c2e761fbb05f582aec188e0b53062189cbc3eba34af0b77825fc107e0c2d0b898b5dc2cc6294d04a5827f42f7a087d0b94859a414d217351e5782c8460ee0b5106d88589c198e22af91238dc3a795f0831054685bb2695f080105fe8244c19161fbd1151827f447e61e23135b49cbe7dee15fd0fde8b99a665f28950af7823bc2dde294d04ee8300417fa3f8f0595859ac2bd61e1b059d85eec3f0e0b47116782bec72560aab0fde8221c16a60c431d9185c0c18461623061582064106a08310bb782c84439e0db105a882d043d8e34f9187c4873e2ffa162704938331c138e09d70f9b834dc4f0922cf8b648953c1bd2087d0534827f458ae1f51055e820641b620c8b0b138249c18560cc704e3832cc3e6e0d371a044953e2d920bfd1ce585ca42f7a1fbd0b3485af419160a691925823542e6a37a313bb85a442e060db106118589c198e370e9fc7c30042d920bfd0fbd8201c160e0b5306218244c2e060c230f118d43c2f7a1fbd043e8322c2c8e1eab0ff585ca42cd20a690b9a8dc3c198e16270f93878dc1b62244705a882d0413120cc89b87c3004118e1fa70b8c8262462f63d0f85a882d025a1f23071c4b4d43e13fa39cb0afe8ed5c2e5a081906768dd2c3f76341706454e83e17fa08990f5a82ed448ea15eb0ef582fac3fd60b2b0f95832ac3d560b070f2385d1c2bf61647144a85bbc7f8e09130b098794c191617030fde8d78a43ef171d16d64fbde3ef62d770efe4dbde79fa26f79dbe8cbb275ef0c010bfe8b5043f9a17cd0fc182c343f1a0b409c7bc29e410e60b8d0482879745eef1e671bbbc331c16ad277785fe8310c1486337785a982b2c50ae170696bbc2ff42c0e0b0705a98310c5e6d3177843987e0a42ef0b8d0fc14f9de2ffa0c0b0f9b85adc3c963f710bd9858ac3fe60853049b87e0c2d8e1e3915904c1de18023b371b4382d025f6f263b0f4b4dede197a09fc93dbc79a418b93bb78f258fdc417661ff291dbc30042ffa1f8d05d1898224b6f0bd1142185ca2536f17fd0fc18829c59ae09d6975bc7bb419da26b78f5082a32756f0cc70f9b4aade3fa6080a995bc5b2418160c550b2a823bc47ae23e7063c8241477060cc49f9bc5b1c3f2d2f378fa585c4a6e6f289510028c9f2766f0c0106058231c16ae1f3705a08792c2f1a09890bd985d72626f17fd0605877f43eba38370fc187f641a0a32378f3382d9c198e0bc70f9b82cdc77ad383786058275c17ae0cc704e3878dc196e3bd693ebc329c76113bd79fb88792c2f661ff291ebc249c71ae3da704e3825e47b5939d78bfe87a9c1b4e2d1706638271c3cce0bd70682824143fb22960916bc7a9c5a2e2cd78663831e45ea124d7843987fca71af17fd0b138249c198e09c704eb8359c552e1f829dabc2ff416a639cb062185cb42e062e430b1187eec10f61f2b05558211c3e8e394306454995e17fa3b2705a987ab43d2616430b814b15e13fa0abd06458364c454528578f958251a60af096b0b5d87dec19621791176187a4c3ca627c299cbc331c178e1f37059b8d0226b2f1f1d062e4965e133a08e89ccbc7f4c17e529978afe87ef410fa28969f4bc792c7ee21f35067a49a5e113a095c9d4bcfc5c3e4d2a978fec83412652f0da10b0c48a5e2c2e0cc70b638345c116e34f09c4bcb90c2ea5289785838905c165626829f8bc331c142d2f178b94821f42bf927178b64825fc107e0a68998bca534795123178b8e831c27a2f294d17304b45e18021ea706d38331c138e1e670f638b36a7c2f0bfd050988f1c3ea5261785838905c16560abd0fc38322a782f24750afe4b05e2c2633e69a0bc7cac108d241785838221c16560aab0af582bec48ea1dfc9bf3c23d4529a1df315f3c946c3d4d33e784b187d4a47cf0c010bfe8302c2ca63fa704e98374c3f16084b0f418362c718e354705a083414118e0ac70f638331c2d8e09c70f1b8279c146e0da70ef98a53412ea0db10438826145ace1e6d052987b125acf0b1d0b7f4d59e10ea247510b385d4a52cf0d8905724c59e16560aea90b3cd2642bd53e679844857f25ccf392b1b33c57f43bfa087d1ae54a99e17fa0875123a82d4c2ea60beb0621832ac2bf617029833c59fc163a0bec9fd3c3004468e1e6706638231c16820b510bcc836c27b4f0c010b138249c198e09c704638359c59b521a7860085ff43e061fd91f408341416820d6705b38f49c16a209c705e38370c124e0b371c554829e2ffa35b10fc1834146ea209d69d93c7dec160e09fd06b682d4a7a4f0c010f338259c1ace0cc70b638271c118e0ae7049382d0416a217d91b2d4a89e784e0b2b0f7d8f71a784f1f7b040382c1c13fa0d6d0ba98c5cc738e1f629fe3c2ff416a60d930f498322c6b96170311e3c290c15953dc785fe8304c2c2617031ce3c308c7ab529c786cd8596c3f0e0b05064582e4c3c8926c785fe87dec11f60b2b0f9587bec3d7617030b0982eb2718f16c9060582d442fb20d0504b38d51c2d8e08550b2a82b9c1b09234786828241414f235b09aa3c30043cce0d6706638271c118e1ea704938f76a6c8f3ba10f7d82cac3ef62f9c9923c23d43fe522478f538a534408d2c4784228370c101524478f6385f1c138e1fc71e434811e2ffa1f0305c6821cc7b0e0cc70b2b82d5c113a1e5c9ec3c589c3e2e) (ReplayFast.packedGroup 6 0x7f91b9c8836e415460a6512fe823742d3a25970f5685e4416da1e110bd05ce4613661e3504dc82a8a8723759105fe5f64617fa0c750bb995644eb230a330b81556463d260c8d0b4e85eb43d5a179105b693a44154609b30bf2821942f4208dd0f0853a461b7225fd0f1982452cd23085112cb51a463f7a7c10bd48c20042fa2329704f652a462bfa1fbd1b3354a46b9220c8b18888d2643f0d5c918f7d857ec16560cab05838311c892317533c48c364c1915589185f083602d12308010ffc85fe42d720ab906c082b64153d5f11855e827f410fa1729046a8e90ace233b7d0ffc51c4610c6317320888a2542cc61efb0afd82cac195616bb0f238311c69de0d930f298d99c19160abd04fe8ec9c53a627c305d682da47b15411185fe97b841b261e930f2997044774215fb06558311c19160abd1b2352846180216c905b885dc411914211843e9f0463e7a09fcae08d27842c860a431ae98a07aa8230bc70553833228823087904825e04612aa1684ac08c5ff43cce3fff0663821cc7b3560118bfe8231c2f8e3a09066387f1c3cce17d7048291f862f461f82bdf0c5ff43d4e0da705d38331c138e1fc70f1b82f5c156e241eb6f0c200413ca17150bb787f542c120b650b0c85a842f7149e185fe85c0c3ec61efb05958201afdc3097d053457b8617fa54e11a5f82cac100e0b0705a982c4c188609131a7789cbc2e061e231a8785ef43f7a087d0bbe9c28460ad54e185fe87cf413fa1dfd0bde87ef410fa1f5d30808d3bc774270a120d085c0c18467ea10ef7831dc191e0aef0bf787f3c1ade15ef04779f1842e5216692c30878c42d9217fd393087e0cd2c20cc70f538e682d2c31f27064b878dc3d2a0c01174382d042e1a0bcd0fe6826c419922d7d0b2e82e9c3fe61fc7055b8fdc2e4c316c905eb8271c1b4e39a0be30c57ac3bd61feb059587cac3d560b070fdd8591c6d655861aed087a54180217fd14af8ba1c3d4e0da705d382d04198e09c70fe382d442c4e0ce70f1b82f5c156e0db10fc18fdc416ea1e391623576862ffa178d0f4a8a57c3d4e0da705d38331c138e1fc7064b878dc17ae0ab71fec506869b820bfcbf50c5a54ad421faf0637825bc944156a18bfe8302ca54250a10bc18374c121e0bcf19ff54a862ffa0c0b04c18360c17c617e30ff18204c18960a4b060785b3c110616830b4589acae1431ed1165f542862d920c0b2510834f43fee0ccf0fd7836fc2e3e3eff2d908e3dc86415b218600821842f1a1fa104828bddc12b94321860085ff46b6220a706828fa0412ce0b670bb382d042d8e0bc70fe382d442e1a0ae7055382cdc132e0bcd0fe6826c4199266218b2e87fcc2fe6177506e18211294430c010bfe8302cef821e5906ac830bc3e5e6401068285ecc3cce096705b38331c2d8e0bc70f9b82b9c166e1e4b1fb883754101616cb05c25df062d920bfd060595b0410aa16550fbb8213c2fbe0a1f1f7f87b448b820c230b819370618860a4305a98d264d88145c1860097b0410c2178d0fd0824143cce0cc70b2b82d5c4d2d5ec186008d6c4d6823e811e8755b06180216c90bfe8302ceb0247410afa877d42fea16f70f2782f34192e169704cb8331c138e1fc70f5382d5c3e6e0927058b85d9c529a1e5d1fb8824142f661e4b06ea833d43e8a67418b9a950028e8373411bff85e6454016b4186828f8741b097341860085b249a820b710bb887dc471ee2f3aa6a0ce75cca823efeaaa0c271c1acd6541860082ff418161ed129c09c104170217d906828799c16ce0cc705e387cdc166e3f71040587f4cd8820b2b058382d4c1886170306118829c16665c418bd98792ad88315eb0f0d82cec2f761f871bd185ca4191634af05b48cddae08316c937c082d4c160e0b2b0af59ee02df0316c904898322c2c8e1eab0ff59ee062e5216690534830042c623e86a9c0c30047ffe3a090682824142fb2086105a05d60618020bfd0bfe8787c14ee0a8f17439320485023fff06828241410c20b41051c9aa0416560b0705a98310c2e060c2329005aa062ffa1f8706458252c706e2b10a140c21cc18026b010f1882d0299030c013480821cc2f667301059582c1c16a6091306458591c3d561feb0b94859a4d6020b41063c824143cce0cc70fb387c147b216b01860082e044fd57301860587e1c1916324b04a58de8c3c9616910f9b82adc198e1fc70b1382e9c5f5569019fff8e8241a0a460104825840616260b53058382cac2bd61f870b948c92c14a237a2a300c30042ffa0a79063c82d04147252018fc19880613ae38370663824ac3c6e1ff2a600c2adc3f8e0ba6aa00cc7fc14d16401860085ff43cb209590f9787ebc18de096f0b0285a547fff1e6719cb82d9a6fff09271c6b8271c14f23dac99ffc5ff4181609d31ced85fcc18f20b3710c08241263ff294d0fa8836c27dff080105fe8b99c3eba3d7f0595834ac2bd61f87064582af413fa324b043e8de8c2e520b69042889ddc1b02170305908308c434e20a69ebfc2ff4100e0b0705a98304c188609130b818322c18461e2304238d43c3e5617bd043e85df43f762d0f0bfe8302c2ca629b70fec834143cce0b670bb38331c178e1fc70f73830dc3e6e0b3704cb8cadc657e0b8b05298a89c2f1a0c7905e6827142f862724995fcfdc410160b33189b4b2fe16da23069a5fc57ac3c360b3b0bdd87e1c467e0c8b055e827f46496087d1bd185e442e51233f8fde88a8c17a239ca9a9fc200417fa0d930f498794c53be1f7b047d82bec16561f2b0555834ac2bd61e1b0f7d87e1c3d76094705b58221c2e060c8b1c9182af41b2234430bc88f85c1b020ab10b9489f0c196a1f210b0c4a77e17fa3f5f0b818590c1486281f0595825ac2d760b07132b82af42d7a35cb064582f441962274306c88e88a7ebf1efb04fd857ec16561f2b06558246c2e761fbb05f58311c4b6e3057162b4a57e46de0d930f498794c613e16ef04bf820fc512a294d0f7d857ec16560cab0fbd8791c17d60c4706458252c117a2b9e9bcfc31d47ee20bd5067a4ae7e13fa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc72f4454ba68f5241690b488200417fa68e906459a9242e06167106b88283414660c5cb474c200418020bfd04698334c2da61ed30f0787b3c1b9e1e6f0f9f831fc17fe1fff1e908360416d20a510f3487a5416421725044f8317414be17991aa887fd45d822e8705a0858e443114969840082ff42dea09f50f56505a610020bfd05d685eb413ea080105fe828343d3a170304698783c3d9e0dcf0f3787cfc18fe0bff0fff8f4841b0208e90bcc87a5416420d550baa83764113e3ea11aa88bb04468e386505f757ea610021e01068085d04e7525ba923d4c3654172a0c74add4c5ca4d75308510b0685eb2e753080104f2826d4eb5217290428823a4178217acbad4c200417fa09950bbb87e3c2e5e0ddf0b1f82cfc2e7e17030f0685eb43d820cc30fe985e64538a0873047188a744a3617f2b554c200417fa16030f018308c3ffa1e932694828043c026ef10f8e83654172a1f950f05831d4fa52096d05b683514f6520aa32b9482ee42c2a0815399455ca610021fe5259451ca62c1a6328bd94c20041ae609b32594c3794e653160d069998ca62f5a16c1062e5f4a610021ead04e082eb29a5371292948826541b2a0b950b1f831d413ca179914e25c4a610020bfd0f058252cdde2167104b8835c4161e178f052787d3c159e09cf0b8082724a3920b39065195f24136a0acb0bb985a743c6617ad0f5682db4d05208f904ec5a0a6ff9208b90b7c85c14156216850b285ff2614220915055887ae4676a1650abe4c5ff4181656c90b4782254b3926dc904478378c706e1f83061c8c8dc3c096dc9b0a487fe418ea08110ba592524e2920c5cace4c27641bb2614938e4c7d5418e951c9ae6491b24ad9209d906ec85fe410221f9124a455b263c660b550b9251b26136a0acb0bb98249413b2169d05f287ab41366096d0551573269e920ab504da82b2c2ee6169d0bd687ab412da0b6d055182d141366170505f285a1414220ab10b2853d263bf24748bba4c20041a22171105d651d26100217fd0538859c4136e0b0f0bc78293c3e9e0acf04e78223cfc92169506f18e0dc2d1e1f83061c9a5262f322088a4a4da8c4196171498596822c42dd96149855c822e43c697e4985aa83492bc930d630f9585c1c3ea5764985a9976242f2616bb0bdc82cac11356a49840082ff495221f5d37788218c8e221f99042c8316414b216590bdb85c3c165e08af05d7821bc2cde09010f808280c120625fd066e99e229f131e8922088c604119167898f4a9ae228f130bd105585ee267ee23ab70f935ae265d0e4ff10bb19b622a71309fd0fde8322c12265d8994e982d4adb131f3d04fe85ef43f7a087d3b4482f943c5e69898f44829ccbd120cc70f93878dc648e30e8af44c595c16ae089d06ae5da26b6120c8b0fc38211c2c8e0b2b0f9587aac2f56096b040d82a6c2d760ceb056d8261c3fd615f9068485acc2e52081106b285e443c5e0cb10f4482db4135a380b0ffa83554145e7b090ff891c2667b208c8bd84d582418015b0986008252c1226383732049882411aa0b550faa85ca4145e082f0af5877ac16561f2b0b5d8ec9cc0e21ead05d6878bc3fea16910f44824d4d4121ff12b04c2d04453a178d06638325c17996a09846487c9c198e3e77114e5882618ea0a3b0f1d87cac15561ebb04a38221cf3e16409865a98024165616bb0f238ec9ce0130acb0b4e87ab2c013165b0fc3927c42f26324b04a253fc63e7a08dd04fe87d8c3f7a087d04038301c140e0b2b0f95832ac2bd61f870f5d8251c3e0e172906458244c11aa79f185a982b2c2d3a29d2a4f8c23ac19b617db0f438342449ca1e34af78cfffc88216ef1840082ff4daa24dd13d98913c4e3a21f99042c8316414b216590bdb85c3c165e08af05d7821bc2cde1f0104819d4c289e3080105fe82794156a09b520b88dd14caa231110b0a82f94160e1707059587cac3ff61e870fc38306c3d76094723488322c12260abd04fe82b2c10fa09b30b9499a441b0259710b5c9d642b2e30bfd051985a742e0629d3064682a8a82e3080105fe8216418b21659059782ebc10de166f048087c0412060cdd12fe94d443d9216bd04fe87ef49f6260710f958211c191609130fa982c1c165608eb066d87a1cbf616071867582b6c130e5fb1868485acc2ec94fb18f1787a2414e646b10be7956c41656175b0f6d824d410f26b310f7287f4c142e0cc70f1b8378c2fe555b18fc38322c12260935043c87d4c3dca1707050b8585c3e560cc70b638251c3c6e08b705658fdc4732d46b185fc82374b1620b2b0fc38322c12261f530b8387c1c3e560cab060d8251c10d60acb040885e444b2d58b18bd58206c2d760b07040885d4c2f227f3186b68e02abe631f270b538331c3f8e1f370b9b8fdc417e57b318af59d544a8616b318be78245410f208a50f72823c4142e0cc70f9385e64159175318efc85f3ce8620913055e87d4c13fa0b070b83821f416561f2b0af58306c3eb609470b948235415962751041785a5494616a3185b682eb29463259706f1879a41a4a39d705178a53417b23ea106825d0c619ba4830aa18c57ac3fd60b2b0f5582c1c2c8e4490a418c5a548d220c8b0fc38211c16561f2b0583833ac15b6098711a0820bcf822087d0b59897f41a120de306b288b5c3c5e294d1498910429ba30a9b0f4d82cac19561f870f8385d4c3ea60d931c615c74610020bfd1ba29954462220b070b8387c1c16561f2b0655857ac3c3617bb05a38306c2e3609470f4d92d442e061e9337a885ca42d7a09fd0fde94a44122608d5056599a441b0216b90efc8965c3c660a5106ec5bd4617fa087d04fe82af4a52216353d48830ac11463bc8a5a8c584cc6a25351a10885ca2c6a316bd04fe87ef4be225290b6a8c7becb922755185958244c48e16551840091a44a5220913055e87d4c13fa0b070b8387c1c110e087d059587cac19560aab06d5857ac2fb61efb0ffd87a1c18361ebb04a3821ac13b61e3b0b94823541596669106c09f64487221e9306469fe443ce60aa304dc836e43c69) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c7049355a962d9217fd3df087e0c14d20b8d043983224179a39252f4450a96100228952d2c898143df609fb0afd9dd2416561f2b0655830ec160e1e4704c38311c8f525d890b5991c441916169d0538879c412e20a4f0fa78273c15960cb504b29a624131d432585fe94494ec4a47a9051d878ec3e560aab0f5d8221c16a65d890f498590c93c1512585fe8300c3c0649690fb187aec3e560c06bb12c200417fa57c50538859c43ce2097106b8828a4149e1f4f04e79a624131e58250f498588c12460b5306b28c644160d582585fe927842c860a4323dc83174196a1e7b05958336c3d0e16b304b255f1610020bfd352487adc19ee0bf70b0782c04ee9216bb0f5d836ecb4b20b2b0f9582aac3ffa164334c4823ac19b61e870fc385c1c1a8e16b30f3b834241916764914058f85aed8b0bfd0fbd823ec19f60afb0b7d82cac3e560cab055587aac11d615eb0f0d8226c12b60cdb0f4387e1c14d61ebb04a3821ac16d60887049d9dd2492d20b5323d49b5e42f260d930f498358c2c861ead0bd6820b42eda0d6d06458f85c196a08d505aa87d54b28a08010b288d4fc1562170105085651610020a010f0085ee42e521fc5352285862fc8b0c010bfe857d43bea0aef05af82f3488227a4584cb87f1c2ecd6a458b598799416117245840082ff413ca0ab504da9dc14140216010f00834042e82468525c2878341ac60a4324dc87dbc132a17770fc785cbc1bbe163f049f85cfc2fba0c01174382d042f322de0a5c2c2ff4daf25a591990827f43bfa47113e9485ef410fa1f5d0bca87e3c1bbe163f0b9f8ec9c165608eb066d87bec1a1217030b118248c2eca69890f2f59a167aca1706a342c200417fa08d3066985b4c3c1e0dcf0f3787cfc18fe0bff0fff85f742c1a488504fe823ec3e561ebb04bd98ca2910b0c010bde8ba1c453a0b41066385a24de0b1f272782c5e641991770585fe95ce4d20a0af50b2787afc10fe0c030f01925a43d761f2b047d8301c13fa1dfd0bde87d743ee61f6305f29a6241abd690585fe9a8141a520a0f3ba485aec3d760dbb2d2c82cac3e560aab052187e1c2e0e0d47395c5a816e1f2080105fe8234c19a616d30f0787b3c1b9e1e6f0f9f831fc17fe1fff04018580cf3f21f7b047d833ec16561f2b0655834ac12f60a0706c082c841bba43f9066e858543fca1f9d05f785b7c11e24f88a1fcc7d8c102a0be5052f937e62dbe75f986008ba1cd33245f98ff882d02f3f3080104fe877f42f7a087d0fae87dccd31216df05f287d8c100e0c07050382cac3e560cab0695857ac18361ebb0f83836047a425d89059087a7411d20a51044f85e647d427ae911a385b7c17ca0beeb87cc20046c8e62b90fae91ee4b4b26d7919909a92414e216710f38825c41ae209b7058785e3c149e1f4f05678273c5d0e5978b6bcc2ff43ef60afb059582aac3df608873e2c565e613fa17bd0fde909e43fea169d3d849e9e416a61e9324f08205417ca168f216c8263af4f30b070b8382cac3e561f8704a382b2c1915427985fe85eb43d5a5d8914e98ec9c16da17070f8382cac78a61f2b06558336c3df60c8b04bd8276c512a1703062e8588c12461e33360c51ee610020bfd06b18590c148649b90b38835c43c520c5d0f3d825ec1af60b2b0f95832ac3f0e08fb0b83826eca71149b9af5c87ab43d761f2b047d8cc8482215eb984168ec9c8e220b2b047d82bec3f0e1f2b05558251c110e72b9856594ae6f1220b52b15cc2ff43bfa1f7b047d82bec16561f2b055587bec3f0e097b04a38221c512a0b5306c987a4c93c2164305218f85c173a0a3d064555ce6100209950bca87e541aee177705c787e3c2e5e09df06ef858fc127e0b3f0b9f82f2418526dd906c082c842fba0bfd371c9696410860d630b2187dbcc0226c58b71cda8e42f5a1ead1d9382cac3df63ba1174391762d4730bfd0b2197f64165a3647286c82ff4f9b249e10b81827e43df60b2b0635825ac3f361f7b058385a1413fa0b530b28823b415615fd985fe82eb4764e0b2b0f7d8a2542e061f6f061187a4c16a617070f958216c3d0a0c1f1ad89a522dbb30d2b0b5582cac3d5616bb276c5176610020bfd3fac8590c165a5a592b6c836041a5616ab059587aac9db30b0705fd8995aadb30c01059082d04a1b27cd924f08205417ca169f0f2f90b663fe26998be6cc7a4c191a0b53058385c1c16561f2b0bdd829ac10b616ed0b42837442ca150d98bac87be4d2921f6ebfacc200417fa6c592d2c87ab4764e0b2b06958336c3df60d81144a85c0c3ede1e930b118248c16a6170704438321c3e560aab0f55829ac10b60afb0bb5827f416da7e590bac9a522fcb308010b429de642ca23fff0558829cc3e4217650f2f5696617fa16bb0f5d82cac3e561efb0b839f1662e061e9305a95b16610020bfd04218358c3c8658110fb79de642d760bbb059587aac1a5615eb052d836042d0a0b212ccc5de6610020c010f568ec9c16560d2b0af58360416420b413acc823ec3e56085b0b428d9d458017599aec485c1c3e56085b0b4296666468e2c00b4ccc7a248e114999840082ff43ea60b070b8387c1c110e0c87059587cac19560aab0f55834ac2bd6089b06cd8596c19b617db0bdd831ec3df61ffb0f4387e1c14d61f6b060d85c6c10b61f5b0f5d825ec2ff6168704a3821ac3d3609db0f1d82bec2ed6332104fe877f42f7a1fbd043e87d74ee926aa92fd4925a4a5d209e5055a826d4983217950fca82e3c167e0bc906c085c0c3e3a0cdd050685acc2f5a1ead05b69e86418ba0cc30f12877c2f433080105fe87d0c126616850b2882ac41142327d0f909b0662eca0914a60cc2ff4903217ad050687a742e0608e9340cc7b3c7a414819840082ff4b7d277e90b38835c43d9e0c5d3ac88322aefd30bfd377885ca419a616d313db56fa610020c0105fe828343d3a170304698783c3d9e0dcf0f3787cfc18fe0bff0fff836046eea0b21044f85e6457a22ec1174382d04f5d216df06f282f9414be0bef0b1c9a522f5d31e891874829cc3e4e) (ReplayFast.packedGroup 6 0x8871dd087d4a989b080105fe956348a6a6a490fbd823ec19f66d79173292ad416561f2b06558590c1486086306b18282c157a0d2b0af5829ac3d761eeb24dc8e4ac2e5217ad04da87d546a7e16510fa088c72ab1b0801068885c44c31a7474acc6c5eec3f0e0c8b06c987ef43dd9618d85fe9b5e4956a1ffd055e89b1a9d1b080104f29523419020a81058885c4412520d29314685a5410ed628da64682af4ee921ebb2f2496962991b5db5144a966d2a91b790d2286913d4165615eb0f0d8226c19b61efb0f4395c34ce1a0d2f0f2f9d3d41a2a1f6eab86c5c5411bd670d8b94821f4d4920afb05558221c3ea60b530bc98364c3d264d0d0b8a878ba9a1b3ba1144a87acc2d2a6de0a286c5c541abd790d840085a54192a6a0d04c0834bc1b5e0a2f227a9a924165616fb255a857ac3d560b550b94824ecb1a96a0dba06913d4fdea0b2b0431834ac3df66cf504f787dbc9269740d840082ff42dea1ef504fa8277c2d7e0d0104408267c93ea4a9132fa82af42efa63b506c98d72c19161fd50b0487e1c108e0b2b0f95831ac187616bb048d831d41b5a161904aa82f442ca165f5a4b4827f42d76087d05958900293eb08fb255a87cac157a1ebb24b45fbd617fa44f50595834ac3df66cf504f787dbc16de6a49229a92ad4daf22e65055e82d542c66164324dc5b3d676fa64f53a7ad1ea4512a2d08b27accbb4d1e944f5861d87dec8f5268f599909a92291eb0bfd068182c0c19a60ad30b6985c2c3e160a0f0f678200c2c0678753eba85b743e7a74750406823ecfcea0b9ca1bac271c1bcd7d75b73a85af492e96d758539834d41b121ee4aabac30042ffa0d050482829e418f2335aa4bac2b7415e23a2d0fce905d611f67e758f95825eabceb3777064b5b9d6e8ea1f7b067d82bec16560cab0555834ac2bd61eeb05038221c7a421f530fb18285476fa231ca63ac7a9c14d174758f9e89d32a8eb0be7050b8309419c978758f6e8785415e60d8705c382cac195615eb067d857f43bfa087d0b5e85ca2af6b1f3d2c5a59ed6101e0acf049f82efc3ffe61b4a5dac2fdc3e9e1ebf352458ed616a6374306765f6d64fba16c8aedac7bec2bf60b2b065582c1c188e52b8a2dac29c42c9e6a48acdad72d43ea569b5860585cdc156e3bb6a8dac36442d6161b5a55a9a922836b1f270b538e0dc198e1fc70fc187cdc2e6e381ea35ac236415b20cd4ad5ac3794d56b0955063a52ad63ef60afb059582aac3f0e0887295c572d6160e529105958364c3f7a17bb0f76512d62cca098ebc5ac335418e958b58626944d2d16b2a410bfe522d6181609d705eb8331c138e1e37065b8fdc4ca6a1e4abb9ac231c1681573585838221c16560aab0af582bec55294b35865c87ce43c695335846e820343bfa21870bd6574d6180217fd12a08341417023bd0b29ac5ecc17e54535b49a9b5e4d4915935b34282eb2d26b0963249acb994d49171359bd088d1aa26b080105fe9875413020859062c836dc1a1e0d2f0597836bc175e086f0537859bc12021f0105018240cd4921f7b047d833ec15f60b2b0f95832ac15560c7b0fc387dac12f60947043587a6c140e08870fa982d4c10c60d93064587a54bbaa1f63041983374159608d505aa877c4fbab1f1d0fce577562fba71d504da82f9415961e2f0fe99a3542f3230e8b4eac7b248f121650b8eac57e43e620810b0ead266410c672450f4a82ff4f6ca0d0304698334c15a616d30f6985c2c3e160a0f0f0787b3c1b9e1e6f0f9f831fc17fe1fff04018580cc3ca17dd3faa563563faa0c74b46ac7c9c2d4e0cc70fe387cdc2e6e32f0bfaac2004c4aa16bb0f5d826ec1b760bbb059587cac19560aab0f55834ac2bd60d9b066d85a6c11f617070f8d8236c1af6161b052d827f416a617bd043e922142f2617290ba085c14d31240e506c09d3942dbe0cb90f3283594196a1f210474857e413e20dd8b12ac200418027a950fbd823ec15f60b2b0f9582aac1a5615eb06cd8336c1836085b0fad825ec110e0b530bc985c14f32a0d8105908ba1c168273950b9490394b32a089eb9cac5b241bd217992aca85b7cd33230e905f88b9e43e4d5595865c98392cb2b1f593c085165664fa0ab0bccad1ca4100159958b949aea410020c0106c082c845d0e0b413a7285eb43fea1799250a8297c13e22afcbd4ac2004180209fd0efe85ef410fa488505c085d04d31216df3a0a8227ca62a0b53058385c1c3e0e0b2b0f95832ac1a5615eb066d85c6c3eb61e9b06c085ca419721e6506b2832d43e4215f906ec827c42e49531594e9835b411da1ff50f4e82eb42f3208013b0a82cac1a5615eb066d836042e520cb90b348359418122bd1066495a943c726ea4bb0ac31ac12d6175b310a82da42e4a0a5f250ac58e43fe26ea50564588567a42165105f582ac4195608ab193e5d056100245e51e90857ac3bd60beb059587cac1956175b05838ec9c15b608ab05a997624175a0d810bc987fd43d3a1691065c879941aca1799065a830245caa1725066485d6414be08a70ff88ec828bcb1755052882eb42f5a0d6d0f4e8ddd416a561e5aa7287d8c100e0c07050385f7416561f2b0655834ac2bd61f5b0f5d825ec19f61f0704fe82d4c10fa0d6d3e9482eb4e9cb16913474553965f3a0cfb065582e1c19ba0af2b472c241488220b390b6f983963faa1e64a072c5d5414a21e84afb2c5b2473ae2347053482d9c3d320c892a085ed96bcca0c6305b18798cc6ca6d7917ce58d9610020bfd0b7a823dc189e09df0b5f925a42d761ebb059587cac11f6170704fe877f416a61fbd05b98a07abccb080106009db14664209fd0efe85ef43f7a087d0fae90c941ac61663215282bd411ee0af706278593c195e09df05ef87afc177e087f06808220492d216bb06dd8ba1c16560aab0fc3890042c360d4706458235415961fd304ce878cc11d2099f05288587c15aa179922d288a74168255a5866385a2479b145a58ff8858e42f4a69a5856488274182d71a5864b878dc156e0bcd1fb8859743fe56ea586538f3a4ed4b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78bcaffec200417fa6efd042c829641b6e0d0f06d7829bc120224750af587fac16561eab063587e6c2d761f7b05838791c2c8e168505a9859441b260c8b1ae582b2c175a17ad06b685a742df96efd8400973f411ee0c4f0b5f87efc1a020881120082cac2d760b0724b482d4c1b2635caae7edd3f4101e0a0f37de5d3f617fa607d04698334c15a616d30f698783c3d9e0dcf0f3787cfc18fe0bff0fff8200c2c063d210f4a857ac3bd60beb0bf582cac3e560cab0555831ac3f36175b0b5d879ec100e0b0706c382b6c1156179b05a985e4c2e0a6a7d05f7999f452621f5d057987d8c3e7a080d05ce599f6120a4411059c879942dbd6a7d8400830042fba1f3d3cca8360416422e8705a0911f415f21e6515ec85b7a88fb168505928227c2ca20a5f250a87fd42f59607db7de82b3c3dfe7e1cafdec2cac2bd56fbda3de8583c139e173f0eff9f8728f7b743d0594826542f2a1f9506bb85ddc171e1f8f0b978377c2c7e1e0b05859e2f43ea60b070b8387c1c16561f2b065587bec14d6085b0f5d87a6c3d2a0ddd335e8238c538966bd840082ff4538a74bd061187dbc2e0639590f9e828342f5a16510f6087d043ff174bd949889a441a0a174111985e2f610c61e950f9e9f0f43df609fb0efd82fec16561f2b055587aac18d61f9b0bad85aec3cf60b07054382b6c130e167b0b5582d4c3d2608010b3985f7445e229c5211e87dbc1ac61f1d289e836041642763ca89ec20042c1a79950bd6834cc2d821ec106925d8f62d6608732d1e8797c580a1e64ad1ecc3a4ebf2093505bc87c9c198e5474a11ecc4c412097c3d944a87dbc45e23bf104825d0f617fa689d0fae82bf419fa755d0fee858f43bee17f70ba78233c2f5e1e3f04df8342c91ba1f5305a98218c2f261e93066e87a54ebba28950b81827bc108622f10482829e4481175dd840082ff43df609fb0afd877ec17f60b2b0f95832ac15561eab063587e6c2d760807056d8261c17360b5b0b559f4a4175a1ead0b82836042ca216430b2685a1416421f63057c87d643f8a1f9f0b599d7e43cca08dea46ec2ff4160e1707059587cac1b3617bb0f7d829ac10b61ebb3e9482eb43d5a24010b289b5742e0a1685046185c0c3d260c8d31da5b5762f261fd10f765d5761002559d0fa989264daa24dd1058385c1c3e0e0b2b0f95832ac3f0e0b47053587aec128e086b3ba49f87414e21e7104b8826dc161e178f052787d3c3c0217010f4a91e7419160d9306158237410227f9d04478378c45e20905059c8dfc489697f9d85fe87fe42ff208a30b818336411867dcca3cec252c15961fd339ce92e76916a2ec0b9cec3004d1aa1e330b478ba1cbb3b0ac9066487fc4eb3b168905a05567610020863224e9f87414e21e7104b8826dc161e178f052787d3c8d3a0a0b04a587a54cd39569d85958791acd3b167329f651a76bb6a2895044787a5445e20905059c8dfc4131e1665066d82b6c16561f2b05838211ca571449d840082c442e22531cb44ed7c74813a7e1d05bb82fdcce39409d8bc787d3cce395f1d85fe820f4187a163d229685bf2ce3b0801308e82c442e22451d0fa987cf4a63b0bfd3ba485aec1b765a59059582aac1486598d06a382b2a8a3b0b070b8382cac3e56598d0f5d82af4ee91611dbf0e87a54e4397e1d8b94857ac17d61feb3d9882cac19561eab05838791c2bf616471fe35c87610020a710b38879c412e209b705878293c2ce617dd0f9e91bb410c66bed255a976d42dfa28950bde87ef4111e0c8b04239a62452621f2b04c78241415b60b390b325afb61416094b29f65cfb612f61f9ca9f6cba1c706e5ded15ec8263abbdb61ed05a987a4c5262557504478a2541ac609fb130287cac12ca09870b59587b617fa0b073d3c82cac14860cdb0f7d85c0c2c460964a376c30043ea62e650b8385bf43e561fbd0fad94a44f4f2094b0fe9922d45d822e87346a82b24199256c90b44917e42d1d70ed840095ed491ea796d0b4087a042ce21e710b14878a49ada09b5056e87cf417fa1dfd047d9b5e4956a2e650f958290c128e0acaa6b6c7cf415ba556d8b24995b63bfa456d913287baaf2db080105fe9ccb43d920dc905e485f242cd216bd38568260410b20c590b2c85edc2e1e0b2f045782ebc10de166f0f808280c12066a490fbd823ec19f60afb255a82cac3e560cab05558282c129608d50b3582cec2f760c7b060d87d6c12f609470f7587a6c140e08871c9582b2c3ea617930fe98218c2ce678ad32d6831343ec54dad8524825242fca1708b2d6c5b24142a15f90bb185f8410620add05788592411d20c090b4882a343e3a09dd0bce82cb415da17bd2a568331c2c4e1e370405823d47ee20db1055b834c43f8e0ba70534552b618161f372e2097a22f15b09e5064a828bc19e20d24b856df4b4d4927f2d04318b992fe5b0bfd3524914d4daf24ab517328590c14860d63046a926e2d65b0a6926008792ae65b4e8d2e968277c2d7e7d2da4fa9d1d2ba5b0bfd2896820f42c7a0daf1990914b65cca08fb36bc87cac2c861ebb0f56544b610020bfd37668216418b20a5906db834bc12020a0304819a9243ef608fb067d82bec2df64ab5059587cac19560aab0f558282c157a15eb0f0d831ec14d6085b0f5d825ec128e1eeb0f4d8281c16d60887049d8e4ac2e5235430fa9821f4bb9a16730fb198f34d3aa5334b1e6c7f84129a7dcd8b2885eb2bb9b0a150afc85f842ca217ad05d685db415ba61cd065a85d2c2c3217893eea5873615960c7506ce85fa42c916ecda626826541b2a0b950bca87e541aee17770fc7858fc127e173f05859a934a99a1f6f050a9d3d44e6244f4aa66c7de4f69a17e5063a913d43c760b2b05558226c19b61e87044382d4c2f261e930b59825943cca1e090bdc5ed363cbe734d04318b994e8e9734d849a821e417fa7475047d85becdaf22e650f9587aac3c86085b049d85a148f520c1f060a85a7c17b20ad505028799c1ace0cc704e387a9c3e6e0b171fb88a53419e96a4d8f0a831d489ea1e3b059582aac3df6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b0655830ec160e0c4723d48e30c3ea551338ffc82a143d3617050655829143e0e1752bb19c268c3f055633850c857f2cc6717fd0f939774cbe620cc70b618595c16ae09d73a1987e0af86768d305bf887dc9867403317605d0ce109a5433844e82d72c8670a9b061d8581c160e1ff9063a87d4c190a1712b019c32f47a414033860085b2413ae0bd70beb8331c138e1fc70f938369c2f8e0ac90664832242d1263d3af69829a287a70c011dbc85b22bba717fd0f9385a9c198e1fc704eb87cdc2e6e3f710ff98ee1418e61f82a8e9c2b24199216893a6997b4e17e20b40b769c57ac3bd60b2b0f9587dec2ef60a7d0afe56b4e2d92162704938331c138e1ea706539f34e515a0a68ae69c7a2414e63904a669c7ccc3f0574d3860085b241912168905349f84c168168d384969b98c3cda730305898227c3e7a6f52afa9c309415c96f53a42987b2410fa09fd0fbd823ec19f616fb059587cac19561eab06958786c11360cdb0bdd85c6c3eb60bdb0f4d824ec7d42495304319258a92a708012d299e18c196a0c350fea85b7cd1ca0bef0bfc87ee414027f83362985c92b4a71e532629831d43faa08190b6f87bb41a5a7d233629c23c4d3314c538400832d419aa7a9122418360415b215f10f925214e100267133c318218ce5261e5526c987dec11f60b2b0f95834ac11d615eb066d825ec85063d212241836041aaa0b21052f9ce0c9bf14d9384fe877f42f7a08dd3d74922142dbe6693052f835547a4215eb0ef582cac3e560807067582b6ce7061f62b349c5ff43fe245a5056487ccc2e6641b4b949c200418ea0c3b051d858ec12760b2b0f95832ac3d560d2b0475857ac19b60c1b0b8d87d6c12f61e9b050385bec7a421dfd2141823748fc60d80b389c2f54196a16c9060582df43e623ea13ef18218cf82609fd0bde92214cc260c893f09829a413aa0bf105649fa8c114e68d50f6585b1c15ae0dbcbf09c7a9c174e7be1066387f1c2e1a71a4b309c33243e4e0ca706638271c3e6e54ad058b8fdc41baa0cf4be09c20043ef608fb067d82cac3e560cab0695857ac1836171b0fad825ec3d3608bb05038f484be860d8123f182374101a088d05a651f8ee9ca1f630474823c413e2699906ec85b7c197215f8bef1c2004f2c65ae30fbd823ec19f60afb059587cac19560aab0695857ac2fb6097b0f4d8221c7a4217530bc9878d4be860d81059088d1cfcc55ae38600827f43bfa17bd34c48ba1c910a16df05c085d046aa2557505f799d8c16560c6b058d82a6c2eb616bb058387fe42ea60dd906b685c9413e21e9d0b28826b2cec708010695857ac1b023d21065c85fe42d361e9b0f95832ac18361f5b0f5d825ec3e0e74e53f9885d4af2c72ec104eb9569457a14963857d82aac110e175305499620afcc70bef065c85fe2dcc74263057f5398ed36a1f82bb31c7ce41b0156638af5877ac16561f2b0fbd85dec14fa09fcb931c7deca4c70b2b06955898e19c25890a131c2c745b5a2ec104718af4412623a44aa31c363416816463840085f041bb178638f369cc0c1626089f05ee9d28c17de63a33eda94e8caf456fa384b582c1ce7460ab0abd1ca4c4d5461f2b0ef59028c18ea61a3061d5ce8e11da1752a9d1c21f4e34563a386d38271c17ae68b51ceb5b68e10021f7b057d82cac15561e1b05b58586419621f211ebe5c68ef8221f7b30d1c2cac19b672a2bf51c5b2415921f2704538331c2d8e1ea70bd3829a43ea209e8b551c2b6cc5466b02b951dac0c526262a3b45a8338c3dc62bd12e9a831e476e174a3b791834ac11560b2b0655830ec3ef60beb063a85e64842240a39e90859a42d7a4f42b791d3f0c3d92087d0bcc9648c2c4a1f3d04fe823ec2df61f2b0f5582f6c127678b4be91c7cf413fa4175062e5348e2d361e9b0f95832ac17b6163b3c5a5648e14be7e230f2a9d88c3d360cab067d9f042fc470c75049d87aac2df67c10bb11c2004c4460d81056c87fe411821f250fad87cac11f67c10b111c2c842fa2080106009408c2ff21f210b0c8d5441a362ec106558ba1c2db6739505a05408e16720cb90b6f87a2414e609353f6153f0edd863d210af5877ac16561f2b054d8376c18760ceb056d831d43caa0cd50b1285e64e70616df0f44829cc126a7ec3059c82de41af21df90bac8332444a22bd8bf61c7b94452e5474b761c59a42d7a66c30bcc93d0acd870c75051d858ec3c76093b0f95832ac15561eab060d85c6c3eb61ebb04bd87a6c110e16fb0ba9877f413fa0d6d20618297c2e4a1e691c055030e2c4a7f832fa1c7bc42c1a0c5ca7a1c20043caa0d5504b482da414be7e43059585eac12d60a9b0b5d87dec160e4e830efe827f42ea61f5d06b6823b4135a0cb121c182fbc3ff24b030f2682b0410217e438695823ac19b64f8304fe823ec19f61f2b065585c6c12f61e9b322182fbcf8861f5d0fce5f10e10020c5d0b06836041bc60b212fb25910e10027f83242187fe415820c5ca421c20042f820c5ca821c20042ff20cc10efc5fe0e10020d8106ec92c0a9f0717bd05ee90e0c17de73830b6f96e0e3d120a7317f897a22e7071e6504b2832e41a11438385ec8378c1a0a48852c0887ccc8b495583b6ba829a2cb070a3b0f1d9e60e3e560aab0f038221c2e261f52a8c1c2b742bf961838f9d87dec1a9a0cad0efe5ba0e13420d80a741c2004163616bb0fbd82c1c13fa175306ec835b42f8209aca941c305c413a1f48a141c20041402160d062e823c41a12699904b285b7a89070bef054a9ac0ab1070c010bee8bb0413ae0dd705eb8af44198e16c704e3878c42c4e1f2704f38369c19920a611a585ac0e45e2667ca581ce19410017303b87687c6411320c99054c85a643d6a0bb50fda9480c3ea60b070595857ace2060a0f340c5c40e10025e03064082a04101e6fbcaf01d580c1a1e0d2f06d7891d2ac07080125018313c13be0d010440890029407607d049f9bef2a40708632ffe82ca4132a17950fca835dc2eee0b8f0fc7834bc2e5e09df06ef858fc127e0b3f0b9f8782c1616) (ReplayFast.packedGroup 6 0x749b84008e0b4be3623b50fc38311c2c8e0b2b065587aac12d608ab0ff58cf32be37080105838321c16561eab0695857ac48597b1b8f708948ab6370bfd0fa985d4c582e0913268d85a4c16460c8b38599860a9a370bfd0b8195a2c3df617cb1f335e46e3f461f82ac8dc3634126229c0a48dc870410e1711b8b098244c7369611b866385b1c3d4e1e273f755b86eb26a1f52a70dcdd041991761b84d78b994ddd5661b8b298218c1ac61663144a87bec2bf60b2b0655830ec2d761f7b05f582aec2f326eeb0f3682c74145a65eb0ffa9dfac18e21e270b6382b9c106e0d850bc283754112577eb8b6485a443ea20dad04d68304c122616bd2b4585ca41bd216350534831d43d4e1e5506638339c170965eb8b6487f3478420c970b4b87d44198e09c70f538249cfdd70a692f75c2cc410e16eebb524826ba9dd708011b9b916542d6251b50bc88b592b5d717fd05c185b3c127e0bbf0f7f963aa85d7172906658286418e96ceb85d187e0a99d708b50f255d3ae191617130fc382cac2c0d78eb848e82732b1d717fd060582f8c2fc61fe3040985a2c5d657f6b853082712bed70bfd054d82c1ceed717f90b9185d4aced70bfd123a8d59c2bd61723399552dae14161e0b3b3587d4c160e17070f8382cac3e560cab0695857ac2fb60c7b0f7d87e1c3ed60c1b04bd87a6c48ea1ff90bfc91ecc196a550abb35c2ff4142608cb0fa585c0c3df609fb0afd82fec16561f2b065587aac10360a9b061d87f6c17d616ab0ffc85fe448ea686bb285831d290d7658337d585c4c8f5216930b0397eaee1660c8ab7d5c2ff42e0676730f7d87d4c165670aabdd5c23ecf3060afab5d5c77f4482e08fb0fa987cac3c0e1712bed5cbb0417ae403304e38369cfb6955ab8fa58332c3ea60887144b82aac3c760afb2b19831d2c3573f370f13506ae3f8a7382bf55d898c10015eab8645899f42f96082b0fb4893c42ea546ab8fc3877f42bfa5cab064589a0c14320b4b32d98e9943de55cab8be582f2c2ea621350b79552ae89560cc72315512ae3e4e0ce7068b8325c815548ab976085f32e15716070b89542ae1a3a0cd10fd8502ae1802562b0b6382b1c134e0dd7045b82d04fb6a612b319583322d657081505f282a7ae6570b2b054d85fe2c657752b048f8327c1a3e2ec1048e8bfd2ea57692b0b7f85dfc123a0b0d0f4682732d25716c91fb8833d413aa2558b095c5ff418160be3040987c7c4aea0ac8bb15c24746505562b8b338279cb455462b853387b9cb457177904e25a8ae17fa0b43050987fe4d5660b2b054d5f0ae10020bfd0fa5960ac10b20a6f0ffc8322ce1660a9aac15c2ff4e39617f9054d87a6c13360b2b065582aac2bd61f87067d85e1c191608d3066982b4c2da61ed30f078373c3cde1f3f063f82ffc3ffe08030b01833ccd3960cbd1e9082864a30569cb8f4a82f74b81571cb840082ff42e461645386587fe41536169b059587cac2bd6089b06cd832ec2f7609070fc38216c3c0e1f9306458200cb1963d210fea8286410321fb905d09092ab19716bd0bb4944cc2e2570cb85fe82d0cad1608d3066982b4c2da61ed30f078373c3cde1f3f063f82ffc3ffe684b2f259952c6c8608010af582fac16560cab0b03822ac8295654b840087f543f72089b064d82cac3e5616070b959052e1b0208d917985792e10020cb905d085a842dbe0b15322582864b8960b2b065d85eec120e1f932125c2bb42e5a0c2cae25c7dec1b0e15fd067987d74b815644ba59a87f6c3e561deb1b215a12e1002468b22c585ca42d7a0d693ec585c4c11b27b8b04d092cd4189231670bed5ee2e10020d81069585cac16561f2b0575833ac9fe57d8b8b038781c16561f2b047585f6c2dd67b0aa2c5c20042bd61deb05f582cac3e560cab0575833ac3fb608ab259a836041b824ff2ab45cc9d417f9668b8655857ea8d170a190bf482b743c92456d0afe5ca2e10020bfd058385c1c3e0e0887059587cac19560aab0695857ac113617db065d85eec3df61f87060d87a6c170e0afb0ffc85fe4664208592bf99102c96157b0b8b9492cd41ad24ff2a585c2ff417126c0b0fae9842caa161fc9064598524a0167672aa85cfaccca17080104fe828642e524b3506c0837043d8208e8b085c2ff411a60cd3056985b4c3da61e0f0f678373c3cde1f3f063f82ffc3ffe08030b018582c19e61e952e05c5e64f8656c0b8afe877f414323eb30f67980ca88170bfd0507820a4191661490b819402e16861f4323b95002e2e3a0ac906389bfceed4a0ca6a7f9c312418ca1708abf9c242c1416082b0fe5858d4146a083504fe857f43eba6df2a1f9c21c42f9a3dc514a65b7ce100245f30fdc82c042e023642a2f9c200417fa0ca3327982444162217110f5b82edc16ee0cf705fb879dcb31a0b1504fb85e642e620b1d3579c3004598208710b138249c198e09c70f538329c99e70cc918ec82a24168164f39b21829c4161e178f052787d3c159e09cf04c782c543d121f3d0616833b41a9e0a73331993c128ee708bd3d3c5edce10020bfd042c8cbb42e0609fd0f7d827ec2bf60bfb0b5e82cac3e560cab0f5582a6c1bb60c3b048d82fac2d5617f9063a85ca48d6a0d810b50826842c317673840082ff4160e1f070595832ac3df61e9b0b81821643ff1627385fe8584c3ea60b070b8387c1c110e0b2b0f95832ac15560cbb05ed87aec3d361e3b051687fe418ea08c30b6c836b416d20cd4abd9c32e412120b64a3d9c2ff42e060a130f6c8230c2db21f430fa98221c15561e3b063a8332c11aa1df11acb596ce2c761f07063a8232c3ea569b385fe992ccfd660d2f06d78280cd1657eb385fe8cbb4664274b3355982cac15360b070ffc82d0c3ea56ab385fe87bec3f0e0c8b23d49d3d42c760b430655932ce3d361ff8ba59c2ff46e626432b259c2ff413be16bf06019a2ce191664333859c2cac3f0d50b385fe8cbb4664275330b818584c3ea674f5058385c1c3e0e0b2b0f95832ac19761f870f5d87a6c145a0c8b0ffc82af411861eacba99c7bec2bf6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b270efe857f42ed2082b0be587ef418ea0c3b0f1d82cac1556166b0b2d82dac3c8a0a3106585ec9e11f60afb0b7d87cac15561eab060d8216c3c0e0887049d9e0ece44d7527865a82da43ed209690efe8905caada1f7b067d82bec16560cab0555859ac11d60cdb050382dac2e120cb10f329eb1c15661f630ba95c89e18ea1fcb05a985c4c2f2216bd167e5b09e188a1f92a613d509c74597427975b82002a84f1f7b3be382cac1a562a3cac13c5b743fc275c6a413c77f42bfa1ebd12ee5809e3dba3ba12bed9a96abf8f1f6915ee89a0a9f8f17cb053e5df1e10021f7b067d82bec16560cab0555834ac3dd60b6b0b589471c3d221e6906c082a84189175c78efe8ba0c2ed21eeb0b58832ac1ad569c78bf283054153d71c7862182d4aa38f1e1d05585871e15e20add04a45fb1e3e96267caf63c2ac42d6250db0bb4995b2ad8f0be904e89416c14917ac786c982e4c14616ac78f369cc0a958f1f7b067d82bec16560cab0555823ac3dd60b6b0b58879a49b5964c7865e925d2898f1efb0afd82fec16560cab0f5582bac17d616ab31cd5fd1e117a4ddaafa3c5cc4a1556f47856a82f641b4977478f248ba0c3fd21728a3a3c7a343bd97b47854982fb2b68f16c9232387edc3e1e1f2f0fd7831bc12de162f24a38331c3e4e1e372d3d82adc3f8e0ba73eda9d91a928f16c90f5387cdcfb6a3f71263d85cdc3f8e16a73b23c332415920c891ce25191e2ffa0c0b242385e0c13a60dd30fc58212c121e0bcf0b2f85fcc3c6e1737066387f1c118e1ea70b539f6d493754847a8c39de1c9f0e578706058292c101e0c0f394353e1e3fee6686bbc3c59dccd0d57878b6499a1c3f521ef739c38331c2e3a6d86b9c3c589c3c6e6a7b047a8a802fb0f091d2ec3c7a342f996d878bfe8275c3e6e3f71363d82cdc178e1e970fe685f341a1a2176a8c3c30042ffa15f50efa85f7c1b7e17bf06cf939ec17996687b83d98a1c18160c4b05258203ce50f0acf2d75835fac50f17fd06059121c10be1e9f174385e64a776403337dd5121e2d920c0b2283824f41a7a097f0bcc85ff4960e0cc70f938325c89762d41056385f1c2d8e1fc70bab85f5cea0d4b078bfe8231c16ae09d7225d82a9c178e1e9716a09d41e3f06087305c6879728a0f16c906059afec1352178b041f85e64c20f17fd29038331c118e165705ab85b5c13ae44bb044e82a9c178e1e973bfd8b5043f0552078bfe87c9c192e1e370664912ec158e0dc70be385b1c178e1fc70bab87b5c1aae17d7044e9dfec3f060d0d0f9982f342cba17f2bbfdc2df410e60b8d0f2e85f34123a0d7cb5fdd6bec2ff94bfbbf708792ae7f70c010bfe997ecd4f63f71049587cdc706e0cc70f33974eacbf70c010bfe878dc99760b36b4fdc5cc42f6149fb8bfe823d4fb6a1ea706d38331c138e1e670f1b82f5c1a0a09050ff99ea6c10155afbba7d823d4fb6a1ea706d382e9c198e09c70fe3878dc17ae7ababa7dd8eec7ee25ebb22dd85ff43e4e1e3724dd8202c1b4e0ba70f9985ccc138e1fc705eb9398aeef71ec71a7c97aeacef70c010bfe857d43bea16f70f2785f7c1b7e17bf05778367c2fba0bcd064b87a5c132e0cc705e387f1c3d4e1f37055382cdc2ece7db51fb882b2410161ea50682539ee192e1e97066382f1c3e6e0b372d3dcfdc498f56a7b84059c66cd8f5727b866482b241912168921e95f1ee1256173304055b1eef97617fca63dc302c3fe6080b0bd985ccc3c95787b8f9396aec198e1f371fb85c1ee2d920ba90bd49c8ea80f74033174394eecdf771f270b539a354198e1fc70f9b85cdc7ee26bbb8ff985ecce7770873158354eeea3a60c00b1ddc7cdc196e0ab706638271c3f8e1f270f6382e9c937545bb866387a9c13ae4d3b24ddc30042d920cc9056487fc42fe2247caf5dc5ff4118e17c7066387f1c3c6e17d73d5ddd96c10155abb8bfe87c9c2d4e0cc70fe38275c2e6e7cbb8ff98202c10e64cd2a65dc331c178e09d705b3974ea89775d9d06005e2ee180217fd0fbb8213c2fbe0d3f045f820fc11de17dd0bcc85c744042352105a08231c2f8e0cc70fe38799c192e17d704828b504f23617ccae9dc341456120904a69dc5a9c3f8e6e5aaa9dc30042d9217fd0afa877d42dee1e4f065f82f342e3a3c21064b823445cf16e3b8f7d857ec16560cab0fbd82fac782d7a3bba1d85c0ab477090f05e7887dc2efd723b8b6787a3c94221f270b538331c3f8e09d7372d5d0ee17fa0a231af1590eeb1d60d7ea21dc344c1595783b8baa82e441509683b86898d50a90771efb0afd82cac19561f7b1f7b97f6e188e5a9ab7edc2fa42fd26da3055855f6e17fa1f530ba987d2c14260d4b0efe85c0c19f60d23065582e1c11e55ddb85838e7f4110d4ddb85fe9066c2bfa21fd059587cec160e1f4d0ba685d4c181a0b230be595a2afdb71dfd120b87dec11f60cfb0fa985d4c16561f2b0655831ec3df61f87069d825ec11761f1d2e6dc200417fa2c6135ad85c0c2d260c8b04898352c173a1f9d05e082432a1b708010f48879a41b020aa105245bd6e16561f3b058385d343e9a17530591830349a356b5b85fe8350c12860b9ca9adc30042d921e4104a082dc42ee20ba90bd485b3c179e09dd0bcc87d243e4e16a7066387f1c13ae2ec1332d87a3cdcb717fd346a9d96e2e661f3327315996e1bca685aa32dc33442f32400aad2dc7e1cbd556a5b85fe91aac16560b0706c387d4c2ea61ef30b798250c1a464d1aaa2dc7bacc735645b8fc38a71c146a0c8aac2dc2f641349685baee98363a90b75e7504ae5c16e141655aaa82dc5b041b01605b8bfe87c9c114e16a7346a8331c2d8e1fc704eb87cdc15ce17371fb8821143fe61fc318bb58e6e463a2e9ca1cdc77f42bfa08bd065e899f41656096b05839be8c15621753060c9466a93371f8338cdc5ccc706d519b8be59bb4c2e51419b8fbd833ec15f60b2b065582aac3df608bb04438d982f5371fc323f056a6e3bfa35dd0afe52a6e160e0887120b82cac155608bd2e4dc32f415f63afca64dc331c102d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4076bbc7c5b24163a658f359b51e3e3dba5d8f0fbd982dc16562683144b87bec3f0e3487321b5763e3dba55773c1b5363e100209010f809863acb1f0c970b4b8331c138e1ea70493829a4529a5eeab0c7ce8b419f60cab043587bac182261c6bb47c200417fa4517042c83164165e0baf0437859bc12020a031d1687dec11f60cfb059587cac19560c7b060d834ec12f61e9b0f8e877e416c6530f359b87abc15ba0cbd057887e742f3a090d04969e5b4155a0d4b047483554a2ed530f864b87a5c198e0bc70f9b82cdc15ba0cbd057887e747ee22ab6bc87ca534a155590f8b6487a9c10ae0a690f3e82cc42fd9410f8bfe8302c13a60dd30bf95383e3d4e085705349983e16621e7d0ef65e83e3d1a485b359b5a83e13ba6d773ebb9cddcd81e0a15228b5f03e110e728b1c785b03ed6ee49f732bb87fdc199e1faf06df827fc2ffe0cdf259b9acdc11fe0bfd056e832f415e23a2d1e7e9776c3ef608fb067d82cac3e560cab0af5831ec3df61f8704bd821ac3dd61f1d16c187e7480ee0a43060a9b5e41a965176a4fbc30042d9217fd0605821542caa1f77042787cbc2fbe0d3f045f8257c966e6b37051f933dc2e3a2d410fe685f34161a0b8d0bc68c6c299ef0bfd041f9c3b4d492091305898584c3ef62e65050f82cac93c21e530b3585eec3df61f8706118248c76465ec1322d82c8410616b778af7823bccaed73778f0a9145cda6e0a0b335b5f5de165e0baf32bb5b5de3e7e0bff32bb5d5de99ce1df8aabbc282cc96d6577b01b8242c141666b739db9f1dc182a517785fe82b74197a0af11d1687dec11f60b2b0f95831ec12f616870f8e9931c2f3a17430699549de3ef61f1d0595831eaf8ef3a2d0fbd823ec19f60b2b0f95832ac1a5615eb063d825ec10d61eeb0f8e89bdc80ef0801056e832f415e2639b2ab685e7415821f2106085eede14e62e8731008fffccead73b7840087e642f6e170f0457821bc2cde1f010f178ba1c14e63fff310099d5c2f9e0a151d1687dec19f60b2b0655823ac3dd61709057882b742c9166b7840082ff43dba1e15325b8216418b209010f80952dc16c61df92e5587a6c44ca15fcaa5bd98dc745964b7b05b857f43bfa6a5b041587da477422195063a582de3ef60cfb057d82cac19560aab0f7d82e1c110e3ba10b798372c2ea56b37858e9761a966f0c9704cb8331c3f8e08c704eb85d9ccead6d378f6e87854512e71373c1b87dec16561efb0fc38ee84c86d71378400824043e0266370efe89a0c165617ab0575958de18222e82b31bc7dec19f60b2b0655823ac10d61eeb0b84830443c91423785b1877e415361e9b0595832ac19f646aab21bd5f6c191544379d1e8325af06f1edd0f0a8a25c3bfa60270f5e889d2c06f0bfd2acb9879c17fa4c572beb87e64a8ad57d78bfe9655cbdae4ed704bb82b74197a0af11d16829cc3ef608fb1fff9880416561f2b06828241418f61f8704bd879e43e3a0c8b0fc187e7418721e330b3b57b5e18026b970bfe53b5e5d0e4ad70f178363c15e273fb054f9a71ca22d4ad78bfe829cc7ffe62013bab82b74197a0af11d16834143ef608fb048282cac3e561e79063d87e1c12f61f830f8e8322c18721f9d0f1987a3aeeaf0bfd39ab9515aceaf0c010bfe83414120a1e790b3c8cd6ae6af080105fe821642cb242a705788e8b4415a08fb051787cac182a1f5b06925655edb2e6657272b9795c142a61970b879b25c3c5d5e578bb78323cd92d4e578bdb831dc142a7496b32bc200417fa5c5730cb821642cb20a2f05788e8b41aaa5d9706925715e142a0c1505b75315e17fa086f2a2bc2b74197a0af11d169776c3ef608fb059587cac18f61efb0fc3825ec3e3a0c8b0fce828cc1a9675e70b815ee5e3d4e0a172ac15ae5e2bea1df505af82f3414e60c9719cb87a5abb2f3b31047d5b65e115e0aef050a9865aab2f16c90bfe8302c13a60dd30be98243c179e50170f6f5865ef22e6517254b5fa5e19161f87062382cac19560b070afd8a254bed61f53351595a2a952f64972a4b9d25c992e45170bb7877bcd92f0a73224b5325e8a2e0c8eba4bd145c18ed5497a28b82bbac92f451705b75125e2d9247170bf9969ecc7ce1f33045b832dc171a7be10b638271c14d2175704ab83624a86547178b648302c3c6e0cc70f5387cdcb22e0a6904be8792c12960c8b0fc382cac3ef63a2cb28bc7f3c8a2f36f71d165e45e19e25116ac8bc5b243d4e5e8906c4829a2a22f3a2d0fbd823ec16561f2b04ad87e1c3eb608252b648322a8c2f175906525e85ebdce09e5050a85f94c42e7c16a90bc378c2bdd621786f185f3cbbcd7c17bef385b242ffa0c0b3bf38274c1ba617d30fc58243c179e1edf04ee9405e2fe61e37066387a9c142e0a69069a8a59aefcf5de705d7821bc2f9e1e2f04ee9fb9ad7cf17fd06c182e0c181e4de6b1f3c5ff43e66499abef3c2cbcbbcf3a2d056e9179a9bcf16cf321d5d79e17fa0b53051187d4a8bcf1f7b057d82cac15560d2b05b58a8f4bd8d61e7866985b4cc98d7ee7853997bc2bdcf080105fe9309c3f320859062c829642cb2170f0597829bc2cde1f0105018240cc9ce17e10afc9339e3d360cab067d8e8b2c9cf17cf2e5382b74512e74a73c339c99c3ef608fb067d85bec16561f2b065587aac2fb60c7b048387e1c4d06085b04a38281c12761f1d06459e0ec11aa082f063a9159c3ea60d4b24ba5159e10c61e530fb182b2cd84e1fd3061985e4c145e1e350f8a82f643f4a0d050f338259c198e16c705f38305c144a6f46b933c77f42bfa48270bb489a0c108e0b2b0f95825ac2ef60cb10476829f2f0cf175305a98218caf4e1dfd0bb487da43d7a16bd13419d3ac16561f9b054255e9e3ef608fb067d85bec16561f2b065587aac3d0e1f87042d87d6c3dd60a0705c3824ec1916783b0fb1823541a96082f063a82c9415e60a2f06d9829943e2a0bd9056a87e942c920d0504788799c12ce0cc70b6382f9c182e0a252c2d50a9e1aaa73fb05175729e14160add32539d29e3fc24ac72c135929eea4e) (ReplayFast.packedGroup 6 0xc8aa93fc7bec5b065fc727e3827f2b8ff080105fe87e6410b20c590b2c85edc2e1e0b2f0457836bc175e086f0b3782fe41536169b0f4d82cac3e560cab0af587e1c3eb60cfb0f8385d4c3d2a79bf0b949887c145e081532df827f4153a0c9d0f92596fe4cfa0a1932d95e6fe197a09fd310f85f2c145e0c8b040a827c4fc917ebf840082ff4d57e0859062c834bc1b5e0bf93d5fd507cff3d5abf9b9d87a9ad57f4e1f0f4a9037c13ba74bf0fee85ebc3c7e09bf0eff9157ae97f68bf04ca85cbc1bbe163f0b9f96e7ad17f16c90bfe8302cd13e081505f2944fc127a0d3d0fd7836fc13fe17ff042f8337c14e61e8906ae82d5c2eae08d7066385b1c3f8e1f270f1b8375c122e0cc9047a879d417e66c7b0f7287cccec65513f86009f8fc1a82523ebf1fc5b2418164a3f37af8315414aa095f360f87a24142e6a3f86639bc12947f17fd0bc1948fe2d920c0b05c49ff7c3fba093d069e87ebc2c7e09ff0bff9a27c17ca0cdf053987a241aba0b573c6f85d5affbf17fd06059177c13a60dd305e98212c121e173f0eff9287cd13e0be50f6f87a24fdb61f3d045e9fc7c2bfa17bd2aefc35745fe20b56a2efc30042ffa7adf04ac82d643f6e172f0f9785ebcd13e0be50497829cc3d1216e5050b9b57c2c2d7adf8b648302c8abe0995062a829543c7e0d3f344f82f94d9bf095f266fc29cc3d126c1f050b8585cf1bf0cc70b6387c9c3c6e0dd717608c91c199140df8fc78233ca6b6689eb7afc30042ffa455f0efa85fd42dee0ddf04df9a27c17ca0b5f053987a2416ba0b570bab9b57e198e16c70f939557e134e7db506645157e17125e5f0bfb87bfc664232ed040a82f943f3e439f046f5797eb73e689f040a82f94189a7edb0f9e822f4fe3e15fd0bde899f416560b070ba996a6c2c8e1eab0ff585ca410fa405f35f39887cd656179f053987a242f325bef2e695017e803e0976bfcfc2a6c3d360b2b0655833ec3e0e1dfd0afe9fb1c3ea55b9f85ca85ddc127e0c290f0582c2cf53d439faccf9afec5d8209d705eb8331c138e1f2706d39f6d4dedd599f8be38d714eef5499f85fe91ea41876163b0f1d82cac19560aab0f7d9aacc3d3608873bb585c0af53f729f2d4fc2054c43e169ea54fc25ec10b9729fa3d48cbb418761e3b0efe857f416560aab0f9e82dec110e69b3053e87a4c2ea5689f9976877f42bfa705b3f4b9407c4cf97f1f840082ff43ef608fb067d82bec65da2ccd059587cac19560aab040a82f94f756089b063d87e1c3ed6097b0f4d8221c3ffa1f1d064585d4c3ea60b9304a182d0c1a860bf9042e87ee414021df0a70fc2f242f92421eab0fc275c3e6e2ec119785e87e17e617f3049592e72943f08f53eda8af9c17e5621fbed59afea843f0cbd3f6d5f07e198e0a17360fc29cc3d120ae4ba0fd7eac3ef5541f854d87a6c16560cab0fc3833ec3e0e48270ba95407e165617cb13305007e2f325b82bff7c86445d815fef8f5387cdc97f65e88bbf7c32d4e51617533e1587d4af7df7db5201956fbe5d821e8d06eb8c61c2eb953ef840087bac3d3609490f2487fe42ff20dc13741557be2cd27a1724f7517be181671ef2cf7c5ff480f60c0aa4f7c59a4db9d71ef847a9f6d43d4e0ba7066387f1c3c6e0ab7040587fcc2f6633073df05ebbe80663160ad77d00ccd1696aefa4fd94bba95df1f2716589f3baa5df4033174394eecf9df17fd0f9382a9c2d4e68d5066382f1c3f8e1f3705b385cdc7ee20d0504829ea6c3fe540ef858e896b2fedf0801065085a32dedf4cf3060053dbef6360800bbb7c2774eef673fab3b7c799c1ace0cc704e387a9c124e3d16b9b7c7b543c95536f8fbd833ec16560cab0695857aca8b54d6f84ee82c743d1a2e8729e7515be79e20800bcb7c275c17ae0cc704e38589c1b4e3d16b0b7c5c74bf5d416f840082ff4875e1f99042c831642f6e170f0597822bc175e086f0b37941bc155e16bd26379b1bc1bc617ceb637c28543bf14c6f854d87a6c9ba20b2b065582dec19f61f0704fe93f1c2ea5506f8b8e97ebc2f9e0a153abb57ebe1802316104eb82f5c2fae0cc704e387f1c2c4e0da70be38a534a75f0c711a10900ba875f16c90bfe9f1dc142a52173e5790abcb95e171d06f18238c2dc608ef0bf7877bc3f9e0aef0fc18275c17ae17d706638271c3f8e162706d385f1c14d2294d3317835bc735a3a2ca157c378c191d7caf86f1831dab95f16c90bfe8378c11c616e3047785fbc3bde1fcf057787e0c13ae0dd705eb85f5c198e16c704e387f1c2c4e0c5706d382e5c2f8e0a6914a690cba965f16271cc68331c1b2e1e2ca197c58b42dde16bd22978b9943dde0b1d0f469983a8a5f1dfd2897835bccc5e0b1d2a6787bbaa25f2341052882c4c160e6e1b0595834ac197665510516598be18020c71043882d442c620b40a517c36142f0a1e5506099f03c3ea57c2fa70785b22b85f17fd2c7587e0a985f171d04e6950be192e169706638271c3d4e0927198b520be2c4e1e371e54823d417e5402f8ba882d02ff9f761b0b5757f3ef72e16c8b7e7c5b245d8209d705eb8331c138e162706d390fcc16620a68b9e7d963c2d9153cf8be68325c132e0cc70fe39493adb9f754f04f28200417fa7ccf0f6e9473c10b20c590537908dc839d51cf85fe9879c8f1d41cf840082ff410b21659048087c042f9e1f150517833c41aaa0d250fad87cac3f5616eb047d958daf99f4d4f326785a542f9e644eba67c5a542bdd54cfb52485bbac99f4517040082ff410b20c590b2c8240c192a17150517878bc1aaa78ad0bad87d6c16561f2b066d87a1c2d360a3b047d857e418ea0835134185acc3bfa1f8906b25353ec3ce0bfcbaa7c2ff4d41e17e530f39853af29f0c010bfe83414120a1fd90bec88c22c29f09dd3b479363cc89d5e4f867f82c74d66e1e8d064b8331cb21d464fb59b9e93e192e0997066387f1c118e524f84eb85d9caae9424f85fe8282c106a1fbd255a9d0ec188649e0b227ce8b479fa1f7b047d833ec16561f2b0655857ac18f6097b043587bac3e3a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8d24557b6863d8a0cc5054982ce42ea631b50bfc75686c9ea0a3ecad0f4a852342090f05e7bdc8415ba1f3d058e85e643d2a09fd063e9fa5c2e62f541357987b7b2343bea16e9082c742f3283c0c0d0c5e643d2a4262df50c30042d9296a10f888224419220a91645082c742f3288a0cb50c5e6417121e952131900ccc9ea2ec15b909734c3e7a5f6b0faf827f41656f541133e74a862ffa09830b6782b743e7a09fd0bcc87a542f7a0c7d3d749fa5dea820adec650c21c5e943162704938331c138e09d70b4b922ab894373cf37e785f33f14317fd060585f8c10261ec4f450c30045e0216c8e450d93d42bed88a18fd88589c3c4e0cc70b638215c15ce4a2f0bac87fe43d364dd10655857dc3e0e1e8d3da385d4bee4364f50b7f6dc8617fa4b6b2859b9c862c6a0c7d313985c0cf6e63eb50f7d76c8618020b7d04638289c16ae16d705a085a242eba09610498835f346430c01046382d5c1682168905ae774868b6a0b4ece90d83fc180216c90bfe8302d424209d306e98212c121e177f0b8e85e643d2a2cc1232d8f2a4905e092706638271c3d4e0ca705348332417e2759cd090c302dfc42812185259af9bfc430c010b64a48843e220891064887ea42f020ca90f7b85c742f321e95232d87ec42c4e1e2704938331c2d8e09c70b9382b9c1a6e4a2f5910d587c3d4a0808c910ff085c443083f5110c5c742f32f7c11e547f0862f321e952131a80842cfe087d04fe9887c806608bd17609fa5cb9a6163506c985d4c160e1f070595832ac1a561e1b059d832ec2f761e9b34489ea44151a23b2d010c5c758043f7c11e548a5343d4e0da706638271c192e1ec705eba1f03ef83162704938331c138e08c704eb85a5d0f832ec11d7b7ef063ff217f90b6c82b645809ebc1afff8d7343ff20b2b066c82c1cbed617530fa988d041a26e1c0c1e0c5cc410e2162704938331c138e09d70b4b8bb04d66df5c185c4b67043c3e0c9f0f8f829dc143e0a8f0bcc87a558381d9c1afff8d7343ff20b2b066c82c1cbed6175311a092dadc383568b0fe59d2cb838317fd0605900cc5d822e872e6994eec103e1f270b539a355ea820cc70fe39fa5c3e6e173704e58fdc4e7761ff2ed60da9241a3d9ac1854f8336411b22c04e560c30042ffa0d410f2c8356416b21fb70f8787cbc18de096f0fc087a554e82162f040a8cbb42f32df410617bbd042e520de942608331dc18184c18b6487a9c14d209d563a082b9c2d8e1e271e5487d4418e216af058e9bbabc1830b270f938339c15924a2f18c182023be831f592fff87fe3de8315eb0ff582cac3d560b070b2385d4cdcfe1f52f3a0c5cc43f61a7418b12a1d038e831f5106c261d061712d1410f4483224125e0be51976bcd041a92c940f9a0c5b2418169941053487a9c174e0cc70fe38205c156ef5413f4b8272c3c9617330f6a83693ea834b6b045e82ae4bed609fd0bfc82cac3d3615eb0655996fc2e5199418b6a85fc5528369a504d27250616ea7db504d29326c3d4dd1418bcca05042daa17f12941826930283b2410b648302c19660a730bd9824bc17ca3cd9066387a9c3e6e0a690f25837a4129617293f4b877ac17d608350f95832ac19d60adb06ad906ab64833cd90663977fc2e665f31066470906180217fd0f64859a4d3fe09e5040a82f94197aec0144208256416b21fb70f8787cbc125e5fcf0f44829cc198e16e50f938585c2d8e555ec420c30042d92af8104a082dc42ee20ba90b6782f3c3d1e17990fa487c9c7a8a787ad7c0c30042d9217fd5ac0877d42fea16f70bef85efc14fe0d9f05af87a2414e60b5d05ab85d5c11ae0cc70b6387f1c3e4e1e3704d3822dc122e0a693eda8fdc41a6a1f4905f985a9415c9cd8186eb822dc5d825a7adac0c5b242ffa0c0b60c08274c1ba617d304258243c2cbe1edf250fa86042d8e0ac704d3829a493760d353e0f87c9b430308a7393d706070d026b2b0f4f8317c2cee0a730f44a3a059d034c332e6963a063cea7db504d38369c2d8e09c70b0b87f9cbea586818b648302d79020c55052a834fc12be6c1f0f448285c2c2e0cc70b6387c9c3c6e0dd71760a80041991bc81e38087ccd3e020c0f056f829cc3d1284810f3a9f6d4134e5abf0b6385a95010184818b64bfc043e3e0ad51e6c8331c3d4e0a1729ff829a4114e0d350b6382b9415ce0aa51f00602062c2e0ae4ff80ce6b413fa17bd2dc167c06c43e0977053987a24d47e17fd0b2b82d5c13ae089d10bb82d738e030c010b6485ff418160b7d788087c4415220c0f0f54825dc14e61e893d0f878dc126e0cc70b638595c16ae16d704eb97a243f2e0ad7044e82d742f7a0b8d0f46827f43f0615f706be8b3345cca0a8b053b87bdc177a1f130686859b3e20317fd060582df4c43e0be30ff185a2c15be0a730f449287de4021f4939ff8229c2d4e0cc70b6387f1c2cae0b570fcb82b5c2e6e089d05ae82ef42fe63965066682b343f5a0d7ef900c30043fe29c0106638231c2cae0b572fe782d04113a1e6105ae670063e4e727af600c5b241816093d069e87fdc199e1faf06df827fc2ffe085f066f829cc3d120d5d05ab85d5c198e16c70f93878dc158e0dd7225d8bb05400308f5363d700061b02526305835fffe19760a2cafffc2a6c3d360b2b065587bec3f0e1f0711da5effe2d920c0b069a82cd4d65973ff8f9382b22a7ff16c90f53829a411120cc8aeffc5b24bfde0c0aa6ffc339c15ce0cc70b6387a9c3c4e790eacffcda442c4d69ff997682e246f6e0bfd0bbe9ddfc141617cb041585d4c160e17070f838221c16561f2b065582aac18f635cd0b8d825ec2d0e1e9b0f1d87c743ff20c7506aa825a419ba70ff046187d0c18b970ffb231834cc18b960ff860085b2416e2094f054787a548cb5777f85fe9fa5c96d65f6b0595834ac2bd617db05bd87e1caafe17530b9185fe43d360cab0b1d949faaaff17070f838221c3e560cab05558306c3d361e3b0ffc85fe4191608d534355b9fe17fa0a9b2fb587fe41686727f050587f2c2f967b7324355c9feecd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7eab5ce8aef442efe81a10b3f6ef463d2a21f6ede8c2ff43ff2676b13166af46cd162894e5e8c3225d1418bd18faa910ebe7a30a9559e8c5e6481ddd3d184438c994532de3d1864987eb347a30c010b6485dc43ee209dd12fe9e83c169dedd185fe87dec15f60b2b055587bec3f0e645b04438322c12460b9338e385c0b73a317fd06058260c18968120d4e8cedf5ff21c9d1860085b2411220a910afb82c743d1a09dd1b0e707463f5e0dbf4ca87fb462ffa0c0b04c1a04833da31f7b057d82cac15561f870443bcb441915d6d18fbd833ec15f60b2b065582aac1a561eeb05b58a8f5b6a1ead1863ea2d4355a31ebd217572b46125a796cc568c28d43c89f2d186e282e4c2ea5d2d1867382b9c198e16c704638275c12ce794ede68c2f14d075dcd185fe834ac2e5608ab059587cac19561f3b0fbd8581c160e173b05f58311c3bfa15fd04a987d2c19160c7d0fde85ca42d7a17130ffe8350cfede0d4cd068dc16cb4b5c0d19c929b61b01a32e873ddb9cfecd38ddf5184ee9043b3ea31ec92af77bd463cce0d6706638271c3d4e092746a875d462ffa0c0b0bf18204c3bde3063056f7ed473aa2776f0bcf76d4610025ec728e385ac4ad8e1728c5a8d57bc2e51f351860087a3413ba6b377a50b1284192e0b9906639646d2ca20c70cea8c5a549added51851f85a541bc69150c6a8ca5347151f5518f46bd2842f61d5518bfe8302c13a60dd30b7f85a5413ba17f317db9acdb32a31ff70667827fc2ffe08ff0af79d33ca42e915184ee9193bc2a3b6517f289b8eb82a34a9104899d07bfca317c55b288cbb43df615fb0595832ac15d60beb3ba36d9462f8a28957fc8659461aa27734f328c8704d66da651bf55858742ec6ff90fd28c7deca6de0b2b06958edf3d4a30c3b0b1d82cac19560d2b0af587bac76fa36fcf128c7e6c10b60b2b0f95834ac2bd616eb6a2867146160e1f070595832ac1a5615eb0f75b514676fa639aca28c354c160ef0510f83711462e6231fec228c589c47aeb85186638275cd16998518fa082543d0a30abd0b5e95a2c18fa1728f828c2cac19560d2b4828cedf4a7dde05185fe9066c2bfa6f5b133e7fe46fd7e1f5d5dc882ca4132a17770fc7834bc2e5e0ddf0b1f824fc2e7e1e0b05859267c13ca5a9eddc8d71fdfb221fdd0bfb8233c2f5e1e3f04df87bfc3bfe3321197687a54102a621f0fcf7f6462d920c0b6120be244127a0d3d059e8592c199e1faf06df827fc2ffe0add0f4aa4a4410be08156fa08cbb5de8217296cb0825fdcd220cdf0feabd504fd2e0c7d62b085d4c15260d93047f824743d1a15ed042b8315c198e16c7064b8375c9155e6918f44829cc1aba0b570bab8235c198e16c70fe387c9c2fce091706129b07c3cea0cc8c948c5895d8020be51976baf05de8217290feab6585ea82080105fe9348c3ff217f9055c832e4df560b430f6cb00043ea5f891e560bd58413ca081505f2bc844125ad6115d08bfc44d6560adf0f6f8363c12ee0b5f310f7fc4618029711062085904181e090f0afb85e643d120a733319833232e230c010b64a6c4412820b710bb885b3c179ee8e0cd88c30042ffa8e116088b64443bea17f50bdf829fc2d921e890539a584416ae1757046b8331c2d8e1fc70f93878dc134e08b7048b87d247ee217f105f9829a42d4a0d35360f7644614e6d11165b0bbb84113a1657066387c9c61d1d1118bfe8302c17a6eee10b7f7044611ea1e753eda87a9c134e0cc70b63878dc2c2ee610c708c367c2cbe0c5f59b0758465ccaec60cb08c7a244ac9e6118f44829ccd83e5abf0b5282fcb742316c906058315414aa17df069f822fcd9bdf2118b648302d97c228750b94837a558220c55052a8257c2f329c11b60f8ea5c61d1ac11860085b25b0221f11044887bdc12ee17990b8e82ec4124e09c706538c3a3b0230c010b64b13842f320c4d47f0830042d9217fd0afa877d4197e0d9f0b8e82734192e1e97066382f1c3d4e0aa73e6963f8737c2177f0f6f8597c524a171d2d6982a2419921f27066387a9c68419be1b5f39887d9d020a9ee5f0e73842e5215eb05f587fac16560cab0f5582a6c3ef616070583857ec2c8e17530fa98b60c15260c13060085b2575c260ff78f08224419220a770f7b825dc2bee1799049ab2786be8e59ff0f627c78716c20c4d0bfe8302d6dc209d306e982f4c3dbe165f0b7f9287dddc31e890f4682d7416ae0cc74e006db862ffa0c0b59b0b2d843fc608130b459d8ac1afdbae18b648302c18aa0a550b2a8257da5c209fd0be59598ba5c30bfd0fa585c4c16860bf9360f82ce43c2e43750562673861bd294e10fbb8213d19c317df069f822fdc4420a1eca70c30042d92f0e16270c250416e217710b6782f3c1b1ee8e18bcc87d243e4e3d452ee97c38618028f610b208303c121e0a770f7b859dc2f323ca90f138249c2d8e09c7069bb36031ec30c4d45b085e65f6c26be763b09887c3fddc761b10fa8084173dfb618bbf8327c2cbe0cd10b8e96b4c18e1cb61867facd8316c30c017eb085ff366c3621f0bcf82a7c14e61e8d0f44a3a0550c1fd618afa877d5e4c21e1eceb0c5ff418160be304098c1931ac30ca737b77d58665daebc177a085ca41bd28e617ae0715863e0eac61065585b649965d96185fe824b5d8c2f16128598282dce41f161840082ff43ffa5f6b0595834ac19760a2d593085df5f0c27e970b1aab1842d261752c730c30042ffa0c4d7bd0857d43bea16f70f2785f7de4c2092d763082afc163a17990b989246c1399f261a617832fb64c309fd133e996fc12260cab370d87a6c3ff217f90f6085ae41b01ec618f369a92358c30bfd058387c1cece60b2b065585a4c168e1e9b06158228c2ff1f861850587d2c199677ef127887d4b50c317fd20198bb045d0e53bb0f9382a9c2d4e68d5066382f1c3f8e1f370f4b85cdc7ee20bcd0ff985f0c62edf7a1860085b2418169d210496a568418aa16550fbb8213c1a7e08bf6ad082c742e62eda10f738279c198e16c70b138325c158e0dd70bd882d441682) (ReplayFast.packedGroup 6 0x17e30441ae744125a8089067f87a34163a590f066387c9c3e2e0c9704e687a5415921e210f8672e262ffa0c0b71c485f8d73a280892f2778e262ffa0c0b54c48274c1ba6c5890bbf85c7418021e950bf9ac6243c6e17cd0fe68331c2f1a0b0d3b9a71626125a80890b7f87a34d66e0b1d61448325b53131e952019a3a2313132d4110bb85f33631316c9064b85a5c3d2e3e0306638271c178e3bfd0f538249c154e0bb11856829a31d1317fd5430885dd50c2993117439d34cd1aa1f2705998331ca95a0a5d2eff7aa261aa23f30d544c22542daaa940c544c331d4641f28986008589c192e0c7105108273345130a953d7770a26198e828986cb858b4f85dbc898b44b2f43b913287511a082c4c2e520b070b5e8294416567fff370d65226bffe1f590efc692261a0a1e6706b382d9c198e09c705e387a9c124e0aa71fa062226169e4a1116fe9acdba11317fd0bc182f3de7a216fee044c2b75361180898496b5843fe130d2b045585aac16560cab0f55b0dc39e130d2b045585aac16560cab0f5582c1c188e0bfb0fa9bd2c42ea5bb09861d8c6b43c759b09bd5fa8ac5d81239ad143a877f42bfa17bd1201a4825a412b9d17e04ae8243ef2be0906f1bd424953617530549b2743ea13c1d1728487cbc2fbede08f284c30042ffa91096f04857d43bea0cbf055f8347552130dcd0b4b9cf3c138e0b9904688fcc322130c010bfe8796412b209af77a8858137c1342af51e87782783a2ae09045fbb5435c13169506f1b554443fa3a2d059585ca418760a1904eebed4501a26ab4dd04f37c53be208ef0bf785bbc2bde0c77064787f3dc411d209951e9d26b2413456f3fa3788262e3afc090f77bd0c5b811fc09843eb67c42e51dc09dcf8bcd443dddec09e658ae7458812a40966f8831dc1ade0c8f0fe7ac7c348131f79580471026180217fd0afa877d417ea16f70f2785f7c1b7e0cbf51f88787b60139009053baafc320130c010bfea5fc43cb2095906ac85abc1bc61695066887814d6820d6705ba8271c124e3ca8cbf8e4fc4179e094f215785a5419a2171d5cf882d3c6ffe69fad5f8c5c7c143e0c9f0547830bd73e2b3b0c9f8fb7c4115ea2f0d1f8c33442e3a9df106f183734886efb70cef8f37c415ddedf1d8f885edd45e1cdf19e7eaa7431be317fd06058274c1ba6177f0b7f8df9c5cc2676f1bd08f69b73e3e9311a7e767c63d92166920b7a7d4353e31f7b2fdeb5b4313e309dd50107c7c61832bd70d8f8c200417faa2f1042c83164165e0baf0437859bda5e28ef10bcc98e8c17baf0b0c778c5f3c3bf2081505f2828bc3c5e0ad50bcc824d417ba63bb1fb8833d41a2e0b1706638271c118e1ea746b074bc613ca0a950efc85f3b45e30bdd6a7870bc61002172106187f3c6180216c905b885dc4129e0a8f05a785e64be8e6ff305a4753c6180216c9307fbbdc43e220891064885e0419520a770f4a92a6c3ea60c130bcc836c43c4e09270b638271c2e4e0ae7065387e1415920ad504047bdc78ee29d710fd7836fc13fe17ff0b8fa888412fde771a54da1dc42ea5c7718f97a33830ee3dcb156b87edc618e21e270b6387e5c18da086d060985cf4482e1f52d9b8c2e142f0a0ad55f9878dc6123e1799629870dc6160e0c4705fd8b60b7ae38bb10400775c61bca0824ceb8c31349536c670d6b8fe9c4117a0cbd60b896a6c19161f7b057dba4c53da217cb0fe582cac155652770695859ac2bd61e1b05b5a26c42e526fdb0b0c827454761c171840087e1c2c8e0b2b0f55831ac12d61f7b0ff5857f4873697b10b94a26c4183208c1114a719c63d2a9a717d38f69c56f6289b0ed38edec580e19a718b9e822f4197a16c94e3887e1c2c8e0b2b0f5587dec3fd697b10b94a26c41bd208f16238671c7af62cc710478a26c398e316c90ba996a6c3ef60b2b0af585ca41bd2c4718bcc82b243e4e08a7066385b1c3d4e17a70534a41c413aa1ee920058247b20e37ea304f482344123dc0718efe8905c3ef608fb0fa982cac3e561f8704bdb76c4d6b66baadbd8eaec5af6352774bd8c77f42bfa0cbd133e87c7416560a7b0583832acbfb61752d5d8c22f4a4ee1dfcc5d8c32c530a20ab0d9d8c35bc123e0d1f30b7a75434763080106c0830c4118216c10b58776c6100208bd0efe8905c3ef608fb067d87d4c2ea60b2b0f95832ac14260d4b0f7d834ec12f608bb2e6d82e741182090cc4d8e1ac416561f876f58822f43bfa2417047d87d4c3e560d4b39f677ac79d620887120b82aacb935ceb185fe87d4c2ea65a9b047d9eeac3e560d4304a192a7b0d631e7b0583aaac43ea608bd06a587e7355630bfd0f3d8581c160e1f530b898250c1a86085cd158c7cf589621dfcc158c2c1c2bf6164716c1772c611ba94b157989c98c9eddccb19e1e915bd2961f4b1b88d82ff369631f275c2892bbb296308dd4f989066d5e61c4b185fe87dec15f60b2b055587bec3f0e08870fa99c46c2ea5f0b1ad7792bbc19920ac9060085b2419121689174398f4b7e6316d10568820233e631f3d120b96c6b5e630bfd0afe877f4117a0cbd7028899f416561f3b0b0382c1c3ea617530b8996a6c3ffa0d430423835343e561f6d0b9d9fdbb26630c010b64831c45982162705a08331c17e24c74ce98c3005426217fcd698ffe4411baa6510695822adb9a20b2b065587decbfb5c531862685c7573a21e952619a04c332632e8729dd7a4c63ef60afb059582aac3df61f8704438b60b226309271f6082733426309c30b10834e30263403317438ebdc5bfa53bacf18c7c643f6a24750af582fac3fd60b2b065587aac15360b070455857ec2c8effd1043185d4c5b0623b50549b70c41afe167f0b988e2a42c4e0cc706cb8215c2c5a1e8d1833770c6189a171d5ce8ad0c580420d1f7a18de5bc5d81b431860085ff4181609d306e987a0c2dfe0c9f0b9887a545cc2482f35798249c198e09c70f738329c1a6e0cc905f9825d4fed654aaffe8e7f445b06bbd11d0767f476fa217ef0f77877bd1fa31e957be8c7a3550c1b7d1944a87d4db7a2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9191c81760662c3ac9e956987a067b352081d060e826bd7fd20da50b99bbf242d920c0b0f5387cdc99d60a68dff4c5b24102e611b060b7bfa6102a0be50b17824bd6bd297e96bf4c29d5bbd197e98b648302d87d20cc70f938205c1992088905348269c174e16c70fe38585c156e0ce504f987ecce6de0da4e1f4c5b243d4e0a176254829a3bbd316c9069a9effc14d217330f539326c1b49b5e98bf8aaa23abd308010fac877e496061ff906c0823043e82e4e90542820942e721704e4f4c58744806a650f8f4c33441b09b1e98b9883313a3d31731066287b9c198e16274274607a63eb209550ffc82a6c792a169af774c5b2419a25f470b138bec4198e1f291ec865ba62faa17391b5a69ba6125a661b061782c4c12aa0b5332ca8d1d418e9aae9fa5887d4b95d32895050ab854417f6d2e99ffc8edf325d3ac2905f678ba63c561fb30ff970ba62ffa0c0b06c182e0c17c617e30ff18203c181e16cf0437824fc769afed0ca74c58841a09e4e98fac8349349d30cbd153e713a6a75e0c00c274c34745151f8e9853987a24abbdd8e9850c858d413fa0abd0645723a611ba9f30c474c5b24189ae0e96fb4a43a62d52d8a8f074c5b241552d8a8e074cbb05e6a180e98baa8ccb3fed3aba90f64b7223bed316c90bccacca43e52166952b4b6da573a21e950bfe900cd76d209d50fa8b29a57ad1bb69864fb8dc3b6d3092d6258a0225ead21e952019a4da4193ef7d16d6064da62ffa09d50fa8b25a4163a16ff5eb4cbb0550c29931346a82e34c0b60dc30fc17d5a63d2a0cff0f8f82c743ea2c968d2b4c2214735a28750b94aec25cf521e9555d4ae74542d1c96986388249c138e0ca70564833242d129330d0b4c30042ffa16534334857d417ea0c837fa4832fd9f5208d1054b85b1c3f2e08370636821b4137a0c92c334e89a43ef2ca691470aa9a5ba9252eed534c2344462dca698bfe8302c1ba60bd30bbf823442e3aac68d134c5ff41816a069046885c75a8d20dd305e9ab1a6801693311d6082fc42f1a8a88ea34c3005af92f7c105648332417620bf10fd082d04118e17c7066387f1c192e17d7176085f345a8223b72e17681a62efe16ef20198bb04c43e5cd305cf9acad2f52175ee7d4c30042ffa15f50efabfd24139997a984aa96353cf530c010bfe8796412b20c6f04b787a55475216af55d4e0224162623410f9ea8ac4160e170753a4827f34753171d0468bb6a43f9e0c71060295504124deda98b64831c480161627069396b4c15d20cc705e3858bc3e6e171704aa820546f3dd9a9860085ff5b1520d410fdb87c3c3e5e1faf063787e04150617997b5485abcec360b1d0f4aa7aa7f1521e8d0f86a0a24198e1f16fb54c24b42e3a1e9572548e6b450eaab491c54826bd0952aca9058385c1c16561f2b065d8306c128e0c2d0438831c43da216912cc68344c3eaa08bd2b9a8965c1595aca98fa98784c3ea6175306898364c3d26568af254c30bd56923ca8e254c222411c984a9d7a48bc5bf1531e8d532482733b1530c010b64acca42c821f11044882a44181e090f0bcca3ca42e3a0bb10b138249c198e09c704eb85a5c5d8289890bfe63ca63dee80890afb82c741762162704938331c138e085704eb85a5cd66e17fd0f468273417da1ec311c86cca6180216c948948250416e2177105d485ea42d9e0bcf0bcc85d243e4e0aa70b538331c178e1fc704eb87cdc3d2e17370f4ab64a42e3aa928ec94c253d01122ec144446a4a62ffa7fef1fb885f345a826ceb0ff9644a62d920c0b5ee4824f41a7a0dbf04ff85ffc2f32fc2904bf85c743d2af7c16be4a18a41991962984eb8331c2f2e1fd771e8618a6180217fd0b44831c42ea2e22905a08331c2f8e0c970fe385f5c5d828988f114c3004118e0b57144e82d03f853c4b14044823fc163a1e955a146b0a646e20856e614c3004b23632fd0be66d0a63e7a09fd60e887a359f92f4a1066f82f954052171f11a0b7224160e08870f6487f5416560aab133e878ece391a0298600a328418e2093105a882d04118eefc986638589c7151cfc9987487a243e4e377704ae75f263e4e0aa7066382f1c118e09d70f4ba1f0377930c010b648f80d17920b411988a1f03179308c72ccf8331da7930b270f93b8f2610120ac8d1e4c3004118e085716a67f72612621decdee4c5b24181694c90bef834fc117e09a90bc585e643d2af9c90b8e82c74107e8089051f7e7261802cec9066487c9c154e0cc705e38231c13ae1e9770e482e051d91e1c9860085ff41682178d04e685f343d861f8304d187a8db641cec98b44a3b26180217fd416482e343d1a0a3f4044820fd65920b41046385f1c198e1fc7064b85f5c3f062ec116a06cb262ffa35215aa485d44158622b1063860b261802ccc906638231c13ae0b4117608d48399930c01064bbca242f9a2dc505a065326180216c90bfe85e65de9215f50efa85fd5fe9209cd064b85a5c198e09c70f5382d5c124e0871053482c641912095cffa4c5c74163a0cbf404482afbde93e34965c46bd2617fa1dfd69e887af43ea617532e488784c4221a749859587cac4cfa0cbb0f5d8251c3eaa0a2d38046ad262d92162704938331c138e1ea706538d20bc693df895224bb525ba92c53106f185fbbba93177f514485bbbda93ff9178a482b342f1a95495fc46d5262ea24b2f0638655262efee9490ba887a5418e2400b0493a4cc4138e27d6f4a4c300579120b4172248231be2930c014b24827954c92d6490b8e82734161abc89066487c9c194e0cc704e38231c3d4e09271a1082d03ac93177f2619659275492ea48f324e44c418e1a6498b648325c3d2e0cc705e387a9c154e3482f524c7a5550c1aa49840085ff418160dd305e985dfc2e3ad4490ba082c35809209cd2617822843d2e0c9f05e3a5224154e165f0f4a9c9eba893bc895190b91263d2a2ff0d224c3004125a80895fc485bfc3d1a0b1d41448331c164e1f27064b87a54e4f60ac904e6878841011c04984008360456620810dfc4c7a549865df89860085ff41816) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175306098364c2f960abf04fe85cf4123a997984e68b1f43f59a97985fe857ac16760cbb0bdd87bec3f0e0b470616bd9e52cf20abf0fde8364ce84e09fd0676832f43e462542fb3cc23755e624a9b11da659e6123a09cd7c5482a5c3d2e16690b6382f1c4cfa1f970553827f46306173d04366c9e6125ac4b1755cb3c25ac220abf0f9ebfda591d209fd0f0fa01e42f7ad07906f182f34192e169704cba9924198e09c70fe38275410ae1f37058b85d9c7ee20cf50482823143e8a1fece83cfb2e415dd90798b3e85ecc3cb9a07985c4bfae500f316c975dcb66a43e5208a9055485aa42cd20d9952b4830042ffa87b96fb4857d43beaa1b8c3dcc30042ffa1e5906acbf064185debb98400829c4161e178f052787d3c159e09cf0b8087f242f32bdb947e8bb6e37b730b135d5ca3f441a9dedb985fe8353cdaa270ed18888584c12260b070b81b86e4a5220b2b0f49827f42cd60d9b0b2d85eec2e5a0b05067687bb419468ad10418786e63f7a5290d0dcffd243c3e1f5173247fae62d9209b70654b66a33d730d9952b47bae7e3e21728d75cc3004159223fd0f9382a9c161a0cc705e38231c3d2e0b4106c685f3375731e6d2bda76ae63bfae8510afe7aae765722474d55cc22f4197a8ab98645858d42e51b2b98af582fac3fd60b2b065587aac160e15fb0b23b1363b9730c01143885ff3d973327d7fc86b2e63f4ad4b9050eb0225307288e8ea5cf60656e72b8b9745c830742cfe16ff44f86e2e7917216ff060eba2e78112a8b984eeb7da39173bf3904eea23a4103a0c1d0b3fbdf0418e2aa690bee85d457791bf39e04482074183a167f068fbff642cd209dd681c6dce63cdadb390bbf82c742e6208710b138331c13aec0e8ed9cc5ff418160d1d7c1c8274c1ba61e83741caa8e419a2bbd10bee9196c5cc2482f0f138249c198e16c704e387b9c18ce0ae70653834dd3a620cc905f98302412ea177504228304c188a17316d1c82a4c1aa60b070f838221c16560cab0555859ac2bd61e1b0fc387a6c3c76fbc16178a98e4196a1fd5041a89a0c19161e333d3c698e618ea0d5505aa85ca44cfa1618ed1cc3004138a0a6123156a8e6193e1f050facae0e417aa173116408589c198e1ee7066282ce43bf23d35054d85a6c16561f2b06cd87e1c10b6d4398faca5ba4b56a1705041aaf3441915f839bcb7b03a370730955750c96ad330731f5d51587a0e63ece0cc70b138b20310730cc50f628314c2ef1d039fbe0831c410e217510698878c5d141ffd98400825543eb296e943ecad76503d20a9b0b4dacf6416561f2b0b35829ac41620c30c3eccedf413c20d2b045582cac19560c6b0fcd82e6c3ca23894d9ecc2a6c13360b2b0555857ac3c3609eb0b94ab7642c1208fd0f247b7663faa5ab4d6ecc7f542c121618c6ecc7d445f620c70daecc5fe43ff21f594d6079766180217fd0f2c825641ab20b59058785cbc195e17af0637879bc12de1f81054182775c3b3de590bccb0767cdb209e5040a82f942c5e092f5af4b5fa587d20cc70f93878dc19927c7b4dac79b662d921f3145ac87a55beb209af616ca39643e521669486c830bd93d2a569050e85abdcca2aa68d16cc34745951c2d985da891d42bd60beb0bf582cac19560aab054d87e6c2eb60b0704558356c2f36b8d93bc771366143aaae91ab37e367c2b2f1e8dc6cc5b243e5290d9061788d05abd216af0b17823442fe2400ac86cc7d4413aa2fb106c28339c198e1ea7622877d66183aff0973ac891d42bd60beb0ff582cac19561eab415879d662d92a6516cd487ca42cd2fc1952b4830bb36b316c90605b8ba411126b2cc5acc2a658112081d060e82874135e16af0b648302d7cb28e590f94859a411a2ea51572c830bdce82162704938331c138e1ee70f9b834dd63d23f71040582f543e6a0c750f25825542e66162ed8acc2b7538a2b859672c785662d920ce726ff8331c16624c74df2cc59d5a3d1de598f4a85e65dfd29058d72ccbec4be8dce59de2cbd9631cb3efc964cc7d9661002c6591dbe99c442ff208d93b317196617fa0d2b045585aac16560cab0f55830ec3c8e0c4705fd831d4146a0c8b045e8344c1aa60acb04c99d64378b30bfd0faabc1643bf26711045c822ac2d560cab0f558311c17f60c8b0b8182e4c3c269450dc2cc2a6c13360b2b0555834ac2bd609eb6a287c16619b20c85133a8354b20b30b89658cb4265e3321eb505da891d42bd60beb0bf587fac16560cab055587aac15361f9b0bad82c1c11560d5b0afd85e6c2c8ec11979cc85895a7920cc764cc7ce6610020bfd06058594c2c5e97e90497b1a642e720cb9055c85c141b0217030f6c87fe43e820a85061782b5593320cc70b138339c102e1fd71e5482e141b4a16cb0449726662d921ea718787c667b032f499594cb66a4103a0c1d04d7affa511320da504d2857cc19ea0d17058b85c5c198e09c705e387a9c194e0d27270d71a662bd61deb05f582cac3e560cab054d82b6c11560d5b0fe2ba463653316c90f94859a5f8320c2f52b4828742d5eaa690b138349c198e0bc70f9b85c5c69e1f4998b64a62643e52166904ea82ba43dd20c2f2005a95a4143a16aecc4cf66a4183a09af77e4ac2631133d3c90663ac2663dceb1e8e84cc5a643c3aff91193e834ac115616ab120182cac19561eab061782c1c188e0bfb0ba987d4c15260c137a5885abc158a1ee7066382c9c3e4e0ce759b882b2396330bd5053a87cc5ac320bb5123a857ac17d617eb0ff582cac19560aab0f5582a6c3f36175b0583822ac1ab615fb0bcd8591d8232d1190b9a96b4c715209af060e8b60bd23308010bfc9410c2cca7eab0f90b0123a23316c969e48331c3d4e30b0e08cc5b243e52b5e90b17b57a4185e1f5117d8831c4103a2d83058e826bbac3316c96c0cb30643e52b5e90b17bf064185e0955063aba86618760a3b0b1d82cac3e560cab06958366c12b6085b0fad87a6dabd1fc198fa88bec418e23ca9040e82c74ff9dcc198b64b66a4103a0c1d04d7ba065a7920cc70f53829a41662) (ReplayFast.packedGroup 6 0x30fd0bbf9f61c2dfdd7258fbd82cac168ed0892d1d9093d7089fb25dc92857f43bfa992550689c16c16560c3b058385d4c2f960c8b0f9ea5ec55c0aedd971427f496189ac52504318a2542cc60d630f7d857ec16560cab0fbd82fadb572bbd10bbf71496fd7e89254c92ae496735ac4b151786649613bac68577b8824b500f18925e7128d00dcee1b1258fcc85edc2e1e0b2f045782ebc10de166f4f126f8962ce6de258626a7b133c4b1e9553127b8963ef6dc25625873897788af245144a7d89618ea0b250692878cc13e28ab8d312c5f74fb5645eec312c7e6d344a085add12c5d6c3eb69a25859587cac3df61f870b838fd33e44b0beb55e88a1d3a44b1fcd0be683435c089a22584eeb0344d66d8225ce12831d4632ab838ee12c9cc451299c25841aa50942cc60d63144a95a2c3df6569d464265097d432be45441269096142ab158e212c2feda5d244c6fc12c2555a8720c75555c87bf410560a190f1a62096106a802505958366c3f0e0c8b6a1cb9e15190980258bd582a6c2eb686457de067f1611161df70ba7836bc2d7e15ff04f785f15778a2ec105eb8271c1b4e17dd3df76ef179b8a081d060e828743efe1e7f060085f742f329c457622bdf05af92aeb904688325c19920bf105d88331c3f427734e6e2ed7143e3217dd2cf76d71666421f7b047d833ec16561f2b0655834ac1b36095b0f7d8216c3eb61e9b144a85f74d7f61f9f040ab7b14163ea22140d0879fc5cca1f7eef62c2555abd19ec58fbc85a541bc6f6c55c4263b1616266ac6fb62c5b2418161fdd049e834f417ee1f4f05d7858fc3d7e0bff0b54827750589aac58bfe8594d2c521f82f962f2b44d49209130b0987dec93c20b2b742260b161712b345586282f142e3eda85389ab4b442f320cc905648799c16ce0cc705e382cdc180217fd1c7b85a25c45229b71ad8820843c42662166826c3163e6217994ca282074163a171d4894823fc12fe41112bda87dec12260b130b098794c1656171f76e8927842cd617bb0f7d87e1c1846a8451d918a6dc3d921ed1041882c84434db3458f8c8226419321eb505da821d448ea15eb0ef582fac3fd60b2b0f95832ac3d560b070ba3857ec2c8e9945040e82c742e3a08ff04bfad2145b059945860085ff44042352105a08231c198e1e67064bb4f24570209050be687e8db971be458f7d857ec3bf60bfb0595832ac15561eab054d87e6c2eb60b9b05ad85aadabd186458efc8200417fa0cf9045082ae4102217030460a1213e48b1efb0afd82fec16560cab0f55825ac17d616ab27756f117ff22cf09193e671176312ec458be68b505c089cc45e574a6c23188b089524dd7d11611569050da22c5cc51071d445b57982cc412622d4549989002b088b16c933a0be283708b092d60a89ab1b308b643b5c427a1173ea2a8458af587e1c168e267d0b94a4a1419159045ca7482d03c08b17fd04c6836343f06df8512928275bbf0b0c010bfe82c341a1a31b0e7c2c5a5ce79e09c705cc8249d54d197858493b13a3cf0b24d3062d69e1617fa0a0b055e8244c4c2e1dfd3af3aeae43ef608fb059587cac19761efb0f5d828b42e0616430f5660e1695361f3d3a3a8f3f43ef608fb54f882cac3e5615eb0f0d832ec18f61efb0fc382d1c14d61ebb04bd8251d930a16f10b068d1a3930b080105fe836059d0a0c8b7568a7d442e5216350504a4a142c3217030be88310c2c86af04e742c2ff4122675e70b81b6c142c8608d50faa9f7338d0b16c9489487ca42cd29eb8ed42c7c9c154e0cc705e38231c13ae0b672aba6ca16114add71065264a162c6a743af142c7e1c2c8e0b2b0f55831ac12d61f7b0ff5857f43bfa0cbd775c63216117a1e3345e86d216fc3a1e5304898a99c19161fbd3a1d6121612660ca4fc42c5a55710b0de304ee9abbb310b0cf7052785ca3510b1e4f7d8272216180216c90fb882f741b1e17997c7478216180217fd0f2c825641ab21fb70f8787ebdde0bf50506176bc16145a1eace782c30042ffa1e5904ac835643f5e0c2f0b57826bc2e62eee8fd82c5bdc1b7ea604ed82c22f44c859b05860085ff43bea0bf50bfa85bdc1b7e17bf053f8320d9009a305923a82fac3fd61e95065587aac2bf6164716c1bf3c39a0b71353d2282f33ea0b0c055a82c799c12ce0cc70b63b266415ce09d563a07e416180216c90f888224419220c0f053b836c42c4e1e27066385b1c3dce09d705738c5846ffe167506ba83314100a0d84d702c2c1d0d621753565496a6c108e1f2b0bbd93f1b4c0b0c010bfe82bd42bea1df505fa85fd419ee0a4f045785efc14fe0c83640282f142f8a1e1f057782a542f320bdd7602a99256009ec0584ea8378c179a0c970b4b8265c198e09c70fe387a9c3e6e0927058b85d9c63fe3f71048287d1419e9c8058f4a82f742f32d004d802c378c1799d0058605b1fe4103a0c1d050e82afc197e09cd7c548325c152e08d1066385b1c16ae1f370fcba41e43c9609bd043671fe617fadcf904319734c16beaef948fc82afd3bf2092d3981bb18418861e530fbd8e4ac16561fbd041a87bec168e7a3acefcc32fc2d920c0b05e68325c152e1e9753248331c2d8e0bc70f9b9251c3f2e1637055382cdc7ee20ac918c18202c2dd208b30b65859b323f30bcd0b4b87a5d4c9209c705e38249c154e3183058eb9d035df31eb50fda891d43bd60beb0f95832ac15b615fb144a82bbc179a0c970f4b8265c198e0bc70fe387cdc154e0b370bb38fdc419921ff30482a0be618120cb3059c82d93b9f3b279065fbc3e448ea35670af582fac3fd62875054982cac19561eab0f0f82c1c2bf6164716c182afc2e620d1d4974a8b63e1f3d0f91cd6a2d83a1f30c0b4dbc8252c117a1dfd04fe823742f7a9779055f82474139a0c97066382d5c3e6e5c410f2e65de7fe12bd792b9a859a54c92d9a905e68378da0f19b79c6bc8322c3f0e0b2b058387d4c2ea60c130549ab5e413fa17bd6ebc82afd7af3aca945b0775e6123a15ed17d6827335af3173d0b8ea65e31af3a979059582c1c3ea6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6704b38359c198e16c704e387b9c15ce0927536a7fb56180216c918ba8241418f23da705a08231c158e0cc70b638339c13cea6d5dd6a8e685088986d5c3aa83135b5a9bad58fa8a7583b5ab16737e6ab022410c6c2e90496b4b542d2a92d4e96ac2b75342992d58fbca1c55dc2a1f5d488a833fbf9ab1e950bee87cc585d21799545c824b410c6b8d50fbcbcf4419fe57b520888794c3ef6bd151c956e3563bdeee257630903bc19fda8d5da589284391ab0c0b0f469f61c123a0c97054b87a5c198e16c705e38595c16ae1f370fcb82cdc113a90790f259587c2d961ecb053665d562c6ad8e9061a87e4c725587558f8c8226419321eb505daa4d5415ee164f05ef87afc177e087f4f1264d562d920c0b57ca87de5e2aaea55062a859542f1e24750af582fac3fd6f2250595832ac3d560a1f0583857ec2c8e289516c1baae46ace0a3f041f82a4c2e62c9e0f8aac5b2418161e3d059e87d3c48ea15eb05f587fade44a0b2b065587aac2e3e0b070afd8591c512a2d83755c87d4c11fe097f06098347419a20a6d30d597d1bd4abc25504878273c179e247505f5832ac2bf62895755cafe5384ab0c010b64b7e5448ea15eb05f587fade44a0b2b065587aac160e15fb0b238a2545b06eab91ab387d4c15260c137fca87c4411220c910afb829dc715216270f138331c2d8e1ee705738c6cbff2ba3055fcac27753c61df958538826dc159e9e24d7cae9e5414e209b70bc787d3c159e09cf7c428223b4f2b16c9123a857ac3bd60beb0ff582cac3e560cab0f5582c1c2e8e15fb0b23be6543eee084f069f822fc155208ef054aad65410c678bb0beead215c9ca0a3edacafaae45b062875041f828fc143e8451516c7e657932a1ff70667827fc2ffebe250af772656189a0c010b64859cc3d2abe957b4a82dc42ee216cf6ad28323b7d2b090f0bf78378c2fba5a3b6844ad215d571f695860085b25752a1f1104488303c2f020ca9570a831db752bb295755cad21410c617dd5312877bde7a20cfed94aee74413bade254f1878a562fba0de3580299dec192e1e9704cb8331c178e1fc70f9b82a9c166e17671fb882b2410160d05047887f4c8c2df895ec4a82b754c09d8958b39a68543ef216950626ac2558112a884d84ac30042ffa0863438a857d43bea0dbf544282774179a0c970b4b8331c138e1ea704938a535070a553b065f85c741a620870c38ac5b256a2a17dd658a827fc2ffe16a9586272c57ea2a092d53c2bb4557c4af3d1067f91c44cf6ac1510fbdaf45616560b472127b5d43da2b17fd06058274c1ba6cca4fa8ad68ed3089b5158bfe8302d070ab9d14f628274c1ba61f8b0bbf8df9c2e3adf510f1b834dc198e09c7046387a9d2f099115858e9acdc192e169739e78331c138e0b997544a8f23dc2b1e6d79626b8562fbace158bcc836c5696216270f138249c56020ac9066385b1c138e1727069bac883342b0c010b64aef9410c6ebe5662283134512a166306b187bec2bf66e3b0595832ac2f7a1f9b061d87dec17d60b9b062382775b572b9d1540aa00542c820869048787a5490765b47600a9017b502b0c010b64825042f520bcf307f87a54e476c885600ac2055a8718015860085ff53fca15f54d8267f9618161e9547f287e2dfa498fe58b648302d3c4a0d3d0bccbe3a49f0e483b2243a1b9419bdbbe58626b022517caebe5863b85fbc15deee64c5f2c5b24fd7e892551f2832a42fbad9a8d1f2c5b257bca08a90beeacca37bcb16c90beea43a58a49ede58b648302c18d21f77042785f7c1a7e08bf0554826a42f169ce50477b31143d2a0c4d0beebc79410c69ae55ee47c796189a17dd7d72820fdb5cad8a9144a85e643df615fb371d920ec16560cab0bdea189418760b9b06239a624c20e5b4704afa1b96d656d438fd72c7cf5dc4a1dfced72fab9535cb89253f5f7ab96512a37370f7d857ecdc76382d0595832ac7dee0c6b04b587dec17d60c472413bbae339cb1f790b4a8378c2fbab4e53c5d7d396123ad224da72c24b549ca94e58bccb9396163a9944d272c28fd1d8acfa4c272c30042ffa1e5904ac8356416b21fb70f8787cbc3f5e0c6f04b7aed94152a179906028799c1ace0b6706638271c178e1ea7049382a9dceca0ddd1fa075d961bc617dd524479d962e3a0b1d0b57826bd1d8ae084ddb2c7f3c2f321e9572ec8218c2fbad36579b2c2f9566cb5cd3049774d962fbac1d9144a87bec2bf66e3b0595832ac18761f7b05f58311c3bfaaad152747d596180217fd05e285f142d6a0db50bdab79943cb2095906ac87edc3e1e1f2f64b2c7ebc3f9e0c2f5a8285a54180991658b8e950bc1b99a16584778287c2d2afe6586008378db749de6585c4831351cc9ee658ef78323c2bde9e24c732c30054ccab6658b208243c18ee17997c82699962ce61e954932a299554caffa50bf78378d0549aa6586dfb499415dd8a658b6485ea4191ed26586f1a0e9324cb084f0bef822fc180216c90bfe8302c2ca616730f4abfe9410aa1655069f8262c11de0a1f0bee8378c2f32a221389a8cadda5a2da8505648799c12ce1e31066385b1cbd8208c7041b87c0c1682089312ba7fe973f4a83a512cea78933f4b09ff290bbdb142bddcfa5860085b24181608550b2a8213c2fbe0d3f045f823bc143e0a956dd2c5e65b50a71350f338331c118e32b70bee878c415920b41041085884d68183a58f4aa0a95510a0c010b64b969416e217710b678323c2f32d5a58beead2c41691e5a5860085ff418169e2505f185f8c3fc60813044185a0c2d161def0f8f8c18c2fba21f759e89a5242f320adf1498835fc19fe175905ec85f64120a4a91062f82ce418f21f7b047d82d04591a0b2b0f958231c1812095b066d87d6c198e0b650f93878dc19660ac90bf9823c43fa6b284c152c5ff41816178306e982f3c2fde17dd19ff732962ce61e957e9285fbc189a17dd06f185fcc943e1e37059b85cdc198e0bc70fe38231c3d4e1e970b53a3114dede0ac90b2f87b7c11e20de57d92b5c942bfa1dfd065e822f43e7a) (ReplayFast.packedGroup 6 0xb370b9b8331c178e1fc7046382d9c2d4e0cc9056485a252089904de9ea85e6526ea1fdd05fb82ebc2c7efb8d43c687de54f1a081d060e8287411fe097f4bc6c5f75cf1bf7c11c5469e370eaa17dd6f0661e37796a15eefdc6c21d523e9bb8d868e824b5271a09e55a4682f942f3293750beeb51143dbd938dc0c685e643d2afd8d0469a4dd3fb1bb68d60c685f7526ea09cf0b3785cfc10fe2cc167c2b163410c60de36cc685fbb8b1b0c017a4685f34161a5462ecc6f4f547152162704938331c138e1ea706539bdbc93761edf565c8597b831b1dff49ba606363e320899064cbba343bfeb3d4f746f3a342e7eb3d4e746c2f743d2ad68d5b46c583d26e9d68df246a9a342cdeb3d4d346c2c3410020c010f4aa4dd4139e087f67c28b3042e520b410af582fac1642093106c682cac195617cd054d822ac10c60de306c085fbca0860b3910a27d2379f0a1fccda46e4dd42fde0de32d1d792363d1acf8504e671236180217fd057a857d43bea0bf5067b8293c115e0ddf04df831fdc11a0a9953027823723eaf895040e83074143a0abf065fa98151e1a0a157b8682bbb1e1bb70d7b86c378d5211b70d8577ab1d413ba0add7d28bd11419560beb050d858ec188ecb0d7f0687a9b961b16c914a6a1435aa1a0a6906f482cc5310a0cbd057887bf42f7a1ded042b8331c2f2e086d0b488334501d21e1eea86c234410da1f970b638789dce81850d8b9e87bf42f7a910d0b3485ca418fa0a190645831d43eaa4c2f0f0f644362d920a690598877b410aefe0d86638325cf1d5de0d8f4aa8dd33c1b0c010bfe835043f321e5904ac8356416b20bb70fdb82c3c3e1e172f065787ebc12de1f810541b77d43f9e1e950626b976410c628950f7d857ec3bf60b2b065582aac3f36175b061d87dec160e0beb05cd8311c16b6eff5040e83074143a09af0b57a00342fba17995806830bd07eaa2d904eaaad23601b900d6006858bb201bd4390fac82555c6e9c00ddaf49de3b001b08150bee858bc2f32b5e9472c7bfd7a7aa84e50fae85e65e6ca179965faa27d5f7ead3d52da3b50e566c9fbf5e9ea824b54dd26eeb0b17ad7a53d51cbf5e9ea830bda7ea661b0b5774fd62d920cd11e54aad243e522fb0c1fac5b25f1b21f2946ec777d62d2aef050b64830143cce0d6706638271c3d4e092714a6b27d4103a0c1d050e821c4135e16af0598aa9a414d1c9f5ebb2a27d6163a171d04d7a3b142d5d91f5860085ff4178a17c50b5a836d42f6af6f50f2c825641ab21fb70f87b2593edeb0c010b64aebd412820da905e78323c2d2a09dd4b5a6ebd795ea177706ef85cfd796a1f6ee57aec49565ea9fd506776cbd61802b665417a833dc2c1ebcb5043b60bd62ce61e950bfe8302d09ea17830fc58273c2fde0c9f4dea8378c3ebaf565060e828751be184f5860085ff5a7aaeb750afa877d4149e0dbf05778787c1bc69165065f82875eaca1f5d58029f9142f320c970f4b8265dc52a0cc705e387f1c2eb61f37055382cdc2ece0b2b1fb883324120a0cdb417c87fcbd6eb93750fa7857bd0d6adcb50fae85875eac99375e9eaa9893c6eb08257b1268dd62d920c4d6bdab3ed56f6a081d060e828743c3af275053885ea43d6e170f0fc78323c169e094f0be2b59d512ea0a8f0668b4f542e62f550e4bac7a35e9418975e9eaa19d574ead3d5050a82b75c4a2fa5162128a255e88a0cab05f582e6c1076163b0623be095444a1e8eeb3af4f545d8209d7066387c9c94218675e9eaa71d574eb4a11391d9996cbba609550faca08941b1df2758b648302da7aaa6250f1e824f4167a1e8b047f825fdef828c74ce3ac2855484aac75856eb109451298c758600b4f55ff6a08e30b718bb0413ae0dd70beb8331c2d8e1fc70bcb8315c2f8ee075066885d45558a0b410666bf723c0ebd3d50bd8821b41262df84ffdaf4f55e9ca0c9706638215c2e624746e7daf4f543fba08cf4fe26ded7624aa7b4ebdaf4f542c9e1ebf531269ed62d92d3d54dda85ea494227b8970da66ed62d92d3d5531282fdc3e9e163f0b54857bc171217c50f98a44a410c628950bcc87bec2bf61dfb0595832ac15561f9b0bad830ec3ef60b9b062382d6d7a6a08ff48da824b54442171d6be498a1c2e3e0ac904aa823c5706991b5a5da825fbc36b16c90bfe8302da7aa17a9250887c9c2d4e0cc70fe38275c3e6e173717609aeecac3d96b58b6487de50d6a0ba94e5a61ad7796a099505bb85e3c165e0bdf0f1f859cd656a0b897a5a6cad7a7aa081d060e82874147e083f06f19e93dd889bcb58b39a32d3b96bd3d54f62672d62d92d3d50bd4aa354191d8cb5e9eab7893e96b16c90605831a410aa0c55052a859543eee084f0bef822fc15521e956bea87d75966a0863431a8378c11deff91046eb4f55c1d22ec1193e8275c1bae0d2b12018331c2d8e0b2b050f8339c13ce096b058387d4c2ea60c13054987e143d8a16910f68832c3966bda350496a18d5dbca08dd769aae8d5dc4aec610bcc828fd7a6b0b1d1a9087a359851ed358400b4f551d8a0b13051fb18d411de2ccd6712a81e42cc628950f9e87bec13f615fb05fd827f416561f2b065587aac99be16bb058382b6c2ef60d0704c382aec188e16ab04af82d4c9f8e0a2d05f285f2d2eaa7d290b5995ecc1b01c635e9eaa53930c6b0bc50be2ae8d72faa08eeed1ac20fc189a78bb0be2a60d43e62d3d5707485c742f32a2216be48a25415920a1f0f7d857ec3bf608f14312ae8942eaa0b2b065582aac18760b9b062382d6d706a57870f4f6e0d6102ad4396fea660d63e62d3d5707485e6544422895050f87bede44a0b2b0b94830ecb68eedd94e088257bbfab0825727467f57a7aa0af5057b8593c195e0bdf043faf893afabf56576f265f562d920c0b69ea821542caa1f2f0befbf994143d9bd58bfe8302c1ba6090f0b4a8378c67fdb3d5cf12b4f562ffa0c0b06c182e0c17c617e30ff18312c1496080f060782b3c2d9e086f049f82efc3dfe1fff1da685b250daa0bc50be287c7c3bde169506f188b5dfdaa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f19123a857ac17d61feb0595832ac3d560b070afd8591c3d2ad3d54ae6820742fbad7650fe78a255c3b195cdece687f3d0b9a08637ce66173650eae084fce6c5f75cecaa488ece6ca255e44aeab916c1b3c13939b0c010b64a0d3418821641048887c4411220c910548821a4136e17b70bbb82bdc2fee1e0f048785e0410820ca97dc687cc5a7aab8cd43aa82e242f321e950beea133410c6a4cd144a87bec16561f7b5e6687bddd8c215f7058eb25d41761bccde9ea85c74176216270f138249c198e16c704e39b61c2e4e0ca771e469337a7aace15063b61336189a17dd7f5c6e337a7aa081d060e828742bee1ef770668bb0413ae0cc70b1385ec3c19beb4d0bfeb4f542d2a17b10b138789c124e2b01066385b1c138e085704eb87e5c1ace09055da687e0c131a0da305f66ed362ffa0d0d05e1831b3d69ba34d0fba859d42e2a1fb10b138331c14ce1ee75a2268d37a7aa09dd646a60d37ba9a1e4f06dfb1233ba9bcd4d04698373c17feb3d4e6a6c30042d920b896b2682dc42ee217a90f5b85c3c3f1e08cf05e7bee35a7aa1799672682074143a094f0f4a85f7416921f27055385a9c198e0bc70fe38275c3e6e1e970b9baa4a39c9b87550f4a85f752d6ade0ceb26c302c3d2a904d0fc58583c139e166f0b9f821fc3bfefb8d0f9885e65c49a0c1d050e85bfd771a177ef126e1d55da2a1f5d4a268313551720863144a87bec16561f7b5de885dfc81deec610b7f65136180217ef06f19043c3c6e) (ReplayFast.packedGroup 3 0xb648302da7aadfcd042a859543eee084f0f9785f7c117eb12d05e285f1542c9b12d8f4aa10b43e6216c969eab7f343eee084f0f9785f7c117e0aa97e16bd8b539ca08eefb16c2e242fba16c90605b7f3418d20995062a8295416ee1f770bc78213c165e1f2f05ef85f7c3c7e1f3f045f82aa511d2086305b1b2cd3f85bdfcd040e83074143a0a3f041f85e641bbad3d56fe687ddc109e1f2f0bef822fdcf19842de9eab7f34132a0b770fbb8213c165e1f2f0bef878fc3e7e08bf0f8ca1d54103a0c1d050e828fd2f1a083eefe6c30042ffac9cd0fcc8796412b20d5905ac82edc3f6e0b0f0f8785cbc195e17af0fd7879bc12de1f810541bee353c1a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [27, 65, 85, 86, 97, 106, 113, 123, 128, 136, 145, 153, 175, 176, 193, 201, 212, 215, 249] := by
    by_contra hno
    have : (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 27 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 175 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h27, h65, h85, h86, h97, h106, h113, h123, h128, h136, h145, h153, h175, h176, h193, h201, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R5.H1 := by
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
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b13 b32 b42 b43 b48 b53 b56 b61 b64 b68 b72 b76 b87 b88 b96 b100 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x62e022e8217400b83f3b07ce03ce86e741738073b8767036740b3a099c019d87a703a740d3a1a9c0a9de029c1c9d064e812702276009c1f1d078e81c702ff70d8e01fe82c7406383a3b068e028e8247402383c3be0e1c1a1d010e870703076041c081d000e87fb03fb703f60df682fb407d83bdb06f602f6867b413d803dbc1dd80dda1aed05760176c39d819da04ed04760076e1f6c0f6d03b686db02db6036c1d6d06b602b6fc12d83cda0e6d03360d36c14d804da1c6d06360236e086c006d0fd683eb01eb61bac0bad01d6876b036b7816b026b4035a1eac0ead81ab06ab4155a02ac1cadc1958095a08ad00560f96c1e580e5a1b2c0b2df01960e96834b40a583bfb06fe02fe867f413f803fb87bf03bf40dfa1afc0afd80bf073f419fa04fc08fde00fc092d0096878b038b6062c1a2d0516808b070b706160216820b400583efb0fe607e681f306f37f05e601e6877341b980b9b0ce604e6807343d981efb83b301b34359a0acc02cd873301df436fa0ccc04cde08cc00cd0fa683d301d361b4c0b4d01a687530353702a605be8253402983c9b07260326869341498049be1c4c044d01be8213075f6004c1f8d07c681e306e3705c606be815f407183b1b06c602c68263403183d1bc1d180d1a1a8d05460146c3918191a048d04460046e097c017d0f3e87c3039f60f0c070d0d860e86fc1a18121a010d0f060706c0c18141a1c0d06060206e080c000d0ffa83fd01fd61bf40bf501fa837d067d7827d03bd40dea1af40af5833d013d411ea00f40f75c0ee836ea0b7501ba0ebac1ae80aea09741e75f073a033e869d414e834fb013a0e3a831d408e814fb876d036d40b6a1eb40eb581ad06ad4056a1cb40cb5e04b408b5005a87cd03cd607341b35013e82cd00cd70e9a069a814d41268026b0e3e0f1a838d018d7f828d008d4386a0c340435820d000d43faa0fd407d5c37a817aa03d50eea06eac0ba833aa09d500ea0f6af076a036a86b5415a805ab0e6a066a831f409a811ab803507d541eaa1b540b5580d5075541aaa09540155f0f2a072a811f40ca834ab043e052a8095438a818ab8115001f410aa00541f9583e501e54372a0b940395e1fbc1d9506ca816503ef601941e95074a81a506a57054a014a8725419280f7b024a044a83c501c57e1b140b15018a874503456051409150dde804507857030a0d0a828540428382b020a040a800543fc81fcbc0fc837ca0be505de01f2c3bc81bca05e50cf204f2e01e41ee5077281b906b9603bc0ae501720edef8739033941b7a04e408e5803907d941eca07641b65c16c806ca1d6506b202b2c12c802ca1e6507320332f0d3202de8299404c838cb063202328219400c83f4b83e901e94374a0ba403a58769036940b48134bf806907a940d4a1aa40aa580a907294194a04a408a5c01483e4a072505920192c3a480a4a092500920f12f07120312868941448044b0e1204de8209400483f8b81f102f14078a0dc405c5806f0271403883d8be0ec406c50d6282b100b161ebc1cc50662813102317075e006287d140d781e8b03a20da282d1406883a8bc1a880a8a1abd04a200a2c15783c8a0e4503220d22e0a4402450e22831101116084400450fc207c2fc0f08370a02bd0e5e065ec0978117a0b8501c20ec2e0d84098500c287a103a1606841a85054280a107217832101214017a0884008587c103c140e0a1b040b05c06083a0a0d0502820482c02083c0a0e040605f0d020502808143808180b02020402800143ff01ff381fe06fe417f21f3c03f9877e017e41e7a073c19f9e01f81ef9077c81be06be60af802f90e7c833e013e7047c007c87de436781ef303bc0dbc82de00de7fc3af002f21e79073c033cc34f014f202790e3c063ce047808790fdc83ee01ee61bb803b900dc87ae02cf783ae01ae435720ab802b9872e032e4097208b800b9c3e701e7207390d9c059cc0670067a1d39029c0e9ef804e078e40c721a380a39808e070e4187204380839c00703fb20fd903ec0decc17b007b21dd906ec02ecf0cec04ec807643db01db3036c0d6c82b6405b011b3803607d641eb207581b5982d6034f43ab01ab3f02ac04ac805643cb00a7b049e072c8196434b014b3809607164027a1e3c0c598116021641f3207981b99e0b9803990ecc836601666099801990f4c86a602a67071e0e4c8326409301133004c0f8c81c606c67c16303a32063d068c028cc123002321e190d1e070ce06181a19050c8086070660c180419040c800607fa783fa01fa437d203e81de9837a017a433d209e801e9c3dd01dd202e906740274c147811d21f680769fc047836d20b690eb406b4c0ad012d201690f340734e06681c3d0d34830f009a61c680c690234821a07ea783ea01ea4087a1ba80ba980ea076a41b5205a8083dc135003521ea907540354c3550155202a81ca9f06540254822a401503e530794039486ca416500653874a034a40a5209280129878a018a434520a280229e1c280c290214820a000a61fc80fc903e486f202f2701e40ee4837240b90339304e400e487b203b27e06c81ac9056480b2073260cc804c90464803207d2707a403a482d243a900a9304a40f24839240c903493c149004921c4902240424c00903f120f8903c40dc4e0b88038906c481620262601881e8907440344f86a2000f4151202881c898122022243e121fdc0709c161006121d09068407eec12100fba1bdd05ee0f04f070403048682407b8141301040e048302408101013800207fc40fe21ddc1bf182fc00fc43be01be3fc1bb80be219f104f800f8c3de01de206f10d7802eee0af019dd01788277073c60cf001dd0f6e813c03b7781b7023c401e21f700f7181dc06dc416e203701d71c1ae035ba057104b800b8c3ce01ce20671056e016ef831c021c400e20fb007b186ec02ec407621db00db1c0b6013621eb107580d58c156005621cb106580258f04580e6e802c419b83e63026e039886cc416600663874c034c40a62093001318237003743c601c63f03180d18828c40460386306180218820c400603fa383f401f4437a20bd01dd181740274403a21ed00ed1e06d01ad1016887d70134608d000d10fa883d401d470da805a880d4402a03ca307280328869402947c04a038a20c5102280428c00a03f220f9103c807aee1b901d9104c8806407a460e9006910d4882a40324781240224401221f100f1181c406c443c220e100611c3420142202110e080608c0eb836ba08100011fc3bc01bc209e100f00f70c1dc016ba1ce102700470e035c00e10eae87d803d860d5c07610db0815702d8780d8075840ac2096001618798039840cc21a600a61c04c012ba046104300030c3f401f4207a01ba1f05d001d0876841b400b4304d000ae806843cb81d4381a80397435420aa002a1832801284114200a01f21e0f2007210d90819702c8603201d21069081480248700900f10838840c40344305100110870803087e042008210d2e800807f060fc007c10de082f000f070ee0052e837040b80138300e00f6081b0435801583c0580398204c104600fa0c0e80168203410ea006a0e0540094100a087900390606401a4105200120f87100310408821b8003818760036040b0209800181c3d001d0206810d400540c3900090200810f80012ef0e2e0d8082c0406003a03068002808240402003c0383800180434020a00020187000300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd1045849f261a3a173c9de4c352457930d7105444cf2678921f1f19a48d5242d7609bb0b2582d2c14961eab15a4837bc699216cf1d64c2004163a0a89064485dc413e20b809a64c388c2d9e17a5042f82c64419316f90f5c8bd26114e0847051349d26191a3c8906564ad266212254899a4c5a9442920def12a48d52670e216ce92a4c5aec2c9617bb152889022429316650b678337c70e20b1d06f8826ec64930c891124c2d2c3d553c4996448fe24756208ff056e834f460933a7105b2837ba7f13338906f78e9c41a7a0add1d58823fa67133ab10f58823fc3e8e3631056e8291c1a7a0e270b5d836ec2c96174b0bdd8241c13f63ad105a18ed027913269106734b2262fba0969135887d74198e17870ff3482261c4e16b89f84c5aec1b76164b0ba585eec120e09fb1d6848c263ece08e70bc38211c198e1747135887ac262131fa50b674842619120ca9059e4b82618021eb90b5c822642db209409904c7b542f8a17849e04c352412220b809a04c59741a5124098f9e826ec1b760b4b0ba5827ac13f62df09bf8c7cf41a56172b05a58232c13d60dfb16f8c24e41a720a13060987a0c63e31efd063e487c6163a3ef18b2e85cf25de317dd04e68e6443eb93af1852e8abc62dba0b729978c5cac5ee122f1840085eec10f60a7b0b2582d2c1196092b0fd587d2c5ee30d310598834442e22205095b8c20043e7a0a4b0bdd8241c75a21efb05a5827ac1a72093905f485fa417020959063e4e9c62d760dbb0b2585d2c2f76090704fd891c654a23ad09c38c273410ba3071858e85cf240e30aad0b5687ab411fe3ab104bf4eec62ee20a8895d8c35243ce20a8891d8c25047b6317d10b7a832b26b630d5d05b9496c617f20b789cd8c5a2412a20831070282f24132a17c906a449ac67e6216889d58c5a246e6217d10b7a832b419ce0ae70bc38211c168e0ac710408fcc63cd2096905e44dcc6180216891b18882043cd20969184882f24198e16c70bc38291c3ece0c470f668b8c62cea09409b18c3004168e17470bc38211c170e08e704a0859d410a21ecc9c18c7a14130a1f1f06f78ff462e321eb897e8c30c4190937d18f9e8798c1ac62bd1863e8cf4616e6087b05a582c1a5ba308690634835224ba30bab0fd5831ac2c960b4b046582bec10f61f071d68c7cf414260c13055187a8c59a30c7d053182dca49a31efb1c68c2d2c13d528d18b2585bac1a7120d184508f6027ea317e506f487b542cb6095b0b2582d2c2f7609eb1528858e26aa30ab312a8cce443df539518b258596a52a330210b2d4c5461a7a2151856e835227ca3164b04a582fac18363a5186dc879e254a31f3d04618ff8244a3094b0fed4f1462d761ebb0b258252c13b61fdb04c687d3240a30d4906a882e025f2329610bdd4de4611ba1fec93c8c5aec62c20dba95c8c2c541651339185a58301a47232f210bbc4f6462e960dba96c8c2d2c137535918b1c828841a7139918f8a87be253230c350bd94c6463fa20c8490c8c5f542f653e918b258286c1c093691854689a462f0e0a669d48c79b41a512a9194d08be0265230947068b8be0279230a4b0fa58592c11960afb053d8db0261230c01158085a227e230b7d0fd9896842f660bb30b298cc462fa617f29188c20043e7a1e590b2c831f417020a7b1888c232c3e95211185c58238a7c230a47052b896826c2308010f9e82e0414961f4b0b258232c3d9616eb053d87d8418fa17e9069c480467d820bc89ff0c5b0c18f92fe18b2582bea6fc30c6d047649f8610da16510f584af863f5a33e1861885ac247c30801053487b542cb6095b0b2582d2c149609eb049c8bb862f42166105c049b8649c216390b75827ac2c960b4b0bdd87bec6d8124e184008ed846d8217bb053d8592c119616eb0fa58958276c30801057d87bec2c960b4b0525827ac4ac30b810fa0824e252c3164b0b5d4c5862c96174b0bdd827ec6d813661864c8226474c30b7d04ec8250264c30d5b050985d2c13f52c6185c38311c2f0e0a4704cb8295c40c325a105d94fe864b4217b297d0c25042f220bc893d0c7e4419f13ba18fd087984170133a184fd87b542e960d5a96d0c2f243fa235c092d0c7ecc189631a094d0cd4041c2d31a1842585fca434308bd05be888842d1208bd05be88484142e0e1705e88211c148e1f31055385b1c18a21f7914e04fc8615f60a129790c252c1835372191e0825024e430c5116104ec8616fa2b2185238385a6643168905a385d1c2f0e084706638229c17921f15067c48486180208bd0b8c87c644c4309411d10c2df43c8e0947068b48886168e1787060b4b0863e2a09f89a10c29541791242185008264270431f470f584a08618fa30218b2585eea4043094b044d4ff061496164b0f654df063cf2097904d18264257830cc104c84cf06184e16b891e0c2e1c7b83178706134b7066b0208bc9ae0c5a24198e0ca714e0c2f2414aa170490e0c5e1c194d3ec18bc38331a5d830ad905be4db067e821f3c9360c598c18f93ac184ec82df2558308bd051187f0c16f93cc18bd688202598324c106094d30615f60c129260c7cf41a1a090d0bda85a0c18f93f4186098284c2cc60ca3063e4ed0619b216b895a0c5e1c170d33418f9e85d0c19860c7c96a0c7f4417913541854e85a741a7939418f9e831f43d061e39049c82e941a31364184b9835cc1a913a41845e87ff41b3132418f588810415193c418b4487ac42d620a5106e882f22508316b10646881063e8e3f8185238799a5f0308bd041182f0c16f93b818f568268c142533818436829d415193d8184d68270c1c1935818f5c89606184617c305be4a6062c8e092698c0c22f4170e1e470bc38251c184e0d170f5c8308c16f92281860082e1c164e0ca704a082ee41bb20bd10b8248206180216890b5887ac42fa208311580c214414a2230184a082f24188e3501852385b1a4a0308bd05a387d1c2f0e0a47060b8389c3d721f3904218288c16f93201860085a243fc208110f984d00616961faa9200c200414960bab05c082afc1a91) (ReplayFast.packedGroup 6 0xe2c985ac34f42e7a0cdd056e820b416e616a3040982bec2df6164b04a582eac3fb60c8706a4835341c2a3e358b3682c2a5c6b0801060087cf4120e0d07058385c1c3e0e164b04a582d2c2e9608cb053585f6c15f60a2b070d85a6c2c760d4b043d87fac18d608130bbe8268c18fa1f1f04dc82d94190608830f81885541a7a173d056e820b41a9223550fe082484760a0cdf15aa8ed541c22211504a085c6441913b559d4882d3256ab17550f2a8349246ab080105c082b441922080505a68795413820d2890aac2574109a0d490b54838b24cab0801060087cf42cc609630571828b4185a0d3d0f2e8257416e60907058387c1c2c960b4b046585f6c1a96087b0635831f41a9208fd046882d942e9a0b8107088350415221f1f108a8cce4128132958f9e87d0c15860c7d0bdd87eec10f6164b04a582d2c2d760afb0b1d82c1c462a096305718fb92462b08130b5182dcc19ba0d3d042682cf42fea0e2c908ac2e1c3f0e1787042387c9c154e2a158f7c8275419092215852e82dca782b0e0b05b94b05610da3c389a0ac9e942cc6096305718fb9451ca0c5d17f2c34f415ba1fcd0fa685f6c3fb60c3b0b258252c2e960bab0483835ec2d0e2eb905b94fb963e7a0ac3063e85eec10f6164b05a585f6c160e0b730f2e85cf4101a3a649472ce5942f76087b0b2582d2c2fb6097b044382c1c16e61e5d069e85cf47af20a291a5c4e5963e7a0c7d047e87df464ca2e658b2585f6c18ba3a65869e87f341a99326585d58241c16e61e5d069e82b743f9a0d4906a6828a418760b0b0ba585a1a4f4b1f3d19628384464f237b9051485a442f920e290648833743e3e173d070e8829416e616a3040982bec2df6164b04a585eec190e0b0b0fbe831f43e8635249052c241c1a0e0b070b258252c16960afb0b1d821ec10260a4d155c4d496100216890f9e85a8c10260afb0b7d87bec2c96094b05a58292c15960a9b0bdd8321c1b960b7b05c08cd04161616930fbe82d941b860c83044187c0c760a0cdf1b8285b8418420da50692832544d8a178706638329c63220bc89362c7c9c132e29910f7c4cb163e7a3d050b258332c3d960a6b0bb582bec1026177d04d185a8c748a0b73066e834f412ba084d0596858ec3c76094b0ba585eac3f760d8706a4831f4172a26458f818362a748b08010f9e8341c160e1f0704a582d2c119616cb0b4d858ec1a96087b06358aae418fa084d0bc687d0c190608830f8182d941a7a173d056e83524760a0cdf1a428aa142dc20a0105704aa161a120b0906d283494590b1e5506944d2161002370505c085b3c3ce20dc1069487f9414313705865082fc42d9d3b05846c87e542d722d390f824f4161756096b046d828ec2f7609071afc8204c2df6094b0b3587f6c500a0b730f2e834f42e7a08cd056e835241c2a3a909402c20043e7a0cdd059e834f42e5a17f504ae8220c1a920b9504d487c843ee935f98f9e85df42d460c7d05b98220c19ba172c977cc7cf42cc609630571831f416e608fd0f2e8233259f308010f65824ac2fb60d310670838847af20d3d0f2e8313416e6092d068388de61296163a9ebcc7cf415ba1fcd06a487eac18d60b4b0465821ec3e0e0c7d05b9823f43cba0d4c993ccdee419ba0add06a482eac18d6164b046582bec3e0e3fb984098bee62d460b729bdcc34f4129a0c4d040982cb4477327d9057d4f6e6120e0b070b2582d2c12560d4b11d4834c243730a1504bc4fae6172a0d8a975cc352454720e151a5c85cf2557335390f9e4cae611060c7c915cc59741a913cb984518b2e62f260b0a9a5cc7cf415c60b0b059987df41b8520b9840082d443ea23c089b9cc258c145a0b7306ae834f266730cd9044285ae45a733dc106534d4e61a5a0813044185df418f931398f9e8304c1426166304b18cba24c73173d061482a2254730bab04838d6c41a913c399774838446fb216cf05348594475621f1f047f8c1246db137d998ec85b3a4fb3164b051d4ef6661320c0095ecc292c1a961f4b0b2582d2c11960afb0583829ec75a131d985348836417aa26d8976cc592c51b136d9858e8cfa24db326b10b9882b1c108e0aa706424f36612560b2b1a6cc592c2e960dbb146cc2c7443e22758906cca66473323b590b2887c7a4eb326590b9e4ed6614a23899152c837bc74e21fa51528887c42f76087b0b2582d2c15561fab1b2cceb241a912659852e8e96651d20b3c952ccf1641bde0a511c4c4f1663e7a1fa515b88592c2dd6165b057d834e412720a13060987bf43d061ea3063c831f43daa087b0f4589ca24b332b4104a04e666163a35a894ccc594414a21f1f1c4c837bc7dd20a4b06a587d2c2c960b4b046582bec160e0a7b12384e26675622319047f4c266170e209984fa825027e3316bb06dd8592c2e9617bb0483827ec65512319860085a24163a33e90b5d87aec1b76164b04a585d2c175617bb0483859ac13f63ad105a189fa41a92172905e48c244198e178705a38309c2d6216a10b5c49fa62cba0c1515f4c35c41a5133e990f885cf4167a0a5d056e8337473d30d4905b9831ac11961f069f74cbb8410012ee991948f4a455523ce89d74c35246802087a9974c31f411460b729e74c9da42d9d2ce986358337411961f0705b94a3a6175609071578835227ed3080105d08298417012769840085f74163a35a913d485aec2c960bab183487ac42e8e3631042387f04114e08e7040b82e04139a2ef10b30821743eba1f1f06f785f2467120d489834cb2244d6209cd06638dea62f0e1f6693d4ce1c441521f6719d4cfb044d6123a98400831841b420b809ad4c292c1a96164b05a585aec3f560b0710f885cf4167a3aa99d788352255530a3511544caa666823ad09154c20042d9e20a90b5d8592c14960b651770837ba4153387104738211c2e8e1eb09394c2d2c160e0b729594c29746653168b05b948ca614d216ce9e94c30042d1217dd118487b34139a1675042e8cf246a9216bb0b2582eac1a9217c90fae87f9c102e1787042382e1c198e174704a082f245912)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26a384a58321a7547092b0bed85aec12621f11193c8598c15c63d789c51c5e1c2c8e08570bcb881827e470c6d0b764bc8e12da0d289b91c2cf419ba0add16914ac8e14da1fec9991c7c643d7123238f90826a27a472ab906094b48e15f63cc30b258a8e27247178705d34a48e108e0dc69891ccd0415660cd5189c4b88e19ba0b729b11c352415ba0b3c9d11c30c470452a2386b183654140922238b448594418a21e7f0bef82f2270471f7f0fef829fc404726b113f04ff0e10da1eb097e1c9ac4798137c386008331c2d8e178705238309c188e312c96e1c7cf411463c3d05094e70e1bbe16bf045f8f3042e7d3ec3857d8f30c2c961e5d1d61c241c16e52ac396e882cf26587094b068348b0e16821e909e61c2bec13f6164b0ba582eac1b762dd10b9e4830e3e7a17db0b5d85cf42daa2dd10fd5821ac1696174b043d82f6c18fa098d06518353411fa0a129f21c38d44d621eb31aa68331a74871f3d066e8362c1306172c9e21c3004117a1fb306718820c3e2608930f79827cc2cfa0cf310ee8a37412821eb905c387e1c188e178704238291c132e0aa70b4b85b1c3d6626b10bea87cc42d621f791a4185f3411c60c849a41c7eb415fd24838b6a8b74454060c129841c30241149208386008aff443ba094105c385e1c184e34dc9981c2ab43d5a0cb10b58859442fbe26b09c81c592c15552903840085f842e6e0b57062e829a467ba173c9d01c2aac11112a0397f082eaa64072961059e4880e7dea3c03859e85cf415ba31749201c7cf42daa2dd104098304c3f56177d05a5821ec18f93bfd862882f2257fb0c010b4487ecc173a179d046487dcc69ba0c2705138249c597a178704238591c170e08c7065382e9c1bce0d470f4b85e5c12821f910b8c832c43e620e3505ea8d9f4117a17a306668faf42f820ad905428310c14861eb305a982b14143a1f2507044d9f64b7a089d123e4e9f618020b470fa385e1c148e0b8707138c4b248fb0c01045e829f43e3231810f5c825041c4e0927165e87e44148e1647040187d1c2f2e2bf492dec338c144e2cbd04238325c3f453ebd845e8848416fa1eb91ee08305a557b16bb057d834f43f9a0812965ec3004184e0a27071385e1c108e0a4705c38229c3e8e09410fc885c644799333d969e8592c2f762c3c969ec5aec12f60afb069e87f3418263295141e8370a5c7b1f3d04098258c2cc60b7318ba831f4787b1f7d05854b0f63e7a1f230651831f4507b0b0314164c0f617d60a1b0483826e416e60d6304024ef76131a164b04ed4cf763e7a16bb0f5d8592c129617bb0fed831f419461f4c90eec5a243f661f910b8c87ae4144e28dd042385b941bca08a7067c4d3763d7216b9056c8848251bb0c0106138389c2f0e0a4705c38331c3e8e28ac95aeccd042f76164b0b5d89f225abb17871aaec5b9c1bce0a6d0bf64a5763e9a315d912887aea42bb09411f2ec2e1c188e1e470bc38291c128e0997052b8345c50b92c5d99a087c742f7629610b9e4a176117a1fb31630896843fa60bd30bd98ee7616fa16530bf94ce7610020c010b4487cf4117a1fb31f7a85cf4616a0e1d04838341c160e17070f838592c12960b4b0ba58232c12560aab053585f6c16760afb05fd828ac1c36169b06a5834ec10f61feb06358204c18da33411528835243e46177d04d185a8c2f920c7d04dc82c0c19061f0318fa88d543f82082104908b7342dd20de5060885c8c44da09ef0fbb833bc2fde096f1c4688db443da178705a38265c42da2b6c90f6c5a243f660ce3066382f1c104e0ca7054b8215c179226b112d0829543e6217a90fa383024148e0bd905cb82a1442220bb295b6c2d1c3e4e23cc91b6c30041c221f911daa8250456aa2c61061982dba42db08bd0fbc87cc41c6a26b10bd985b1c1c063b209136c2d945e9a2dac9636c22f43f660de7060b8215c103a0b7d12d082f4c3e3217f30f5c8594c124e17b31ed6c591c2f2d2dad8600822f47e5a0cb5055a826fc1c3e088d05338799c1ace178705238251c198e1f47069389ac43d721f790f984a2b6128226b10fc887cc27e5b212d1796c3004117a1fb30f898224c193e0db304cb85e5c2f0e164705c38249c625b3fd104a0484b6180208bd141682ee4164e17271516c5e1c148e0c2706238385c3d72242d84a082a6416f9282d8600884843d72318112808289c128208470fc88229c479b09f9041a87cc25b9b08bd0fd98ba341a463e0d05b28eb345e9a374d1b66cdb642ead26cd860b82df2759b0c01045e87ecc19c60cb5055a87ad4111a0a670bc38379c152e21110bf64bd366db216769ba6c3004117a2d4d067482ba42e5e17af12a64b5366db2294c9aa6c5e1c132d254d8f5c8f7046b81294d860087ecc19c60a4f142687e4412820b870fc385e1c108e0c270b4b87ae411c60cf310904a136117a1fb31bc687c4c424220c89bc6c30043f660ce3136285e1c170e0cc7054b8250411c61719067982bcc2de6250110864ba367bea2e0d0fb7827bc3dae1f77067785fbc179e096f1f868e2362d4a0d6506278d8341add3f0d86008a83416de1f9506198321458c20ca70553825042f0e08470fc882d1c158e210d935887cc27c1b36d906274b83616ca260c9b06c25c42e11260d95068db6447e92a0d95aa8ed541c221e4d0fe485bb42d260a530f5283494192a0c85065385e1c168e099715fac7cc41c6a17b291facec143c9d3df5845e879f412fa0bb70f478cbd41bdd31f5840082d446ae93ef58b5d836ec2c96174b0483827ec7f7132f5840089954776a0b510fa88f9d419ba082d18ba8c2d4120e0b070f838592c169608cb049585f6c1a960c6b1abac2e0441720b4d046082cc262eb1e5d04ae8e7a27ceb1f3d069e825741a920bab0bd587eac2c96094b05a5825ec15f6163b043d8204c6682177d04268370c11060e2c9ddacb8d418ba30b499dac7cf4736a0883135a838b446f217aa9cdac7cf418fa0dc30fdd834cc1296098706c549ad63e7a08830f81885541b161e3b0ba58361a696b1f3d051d85eec6572) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178705238251c132e0e170b2b8af4a79f708010b528799416de169506f88349413520d210bac4bdee3e7a0c7d06e185eec2c96097a99bdc2f741791237b8f9e891ec7de6164b04bd82bec102609a30bbe85a8c4ba62f53063e8220c62a608dd066e82b743fba20bb1d51491ee18ba0d3d0b9e8237419ba0add070e8cb2c4ba63341105d8b6ec7c1923bb8bd382a927b771f8b0bf94b6ee16ca31bb0bd7821bc3cde373a98ddc22f43f6632bb1f9d835f411260c770bc78e12a657708bd0fd98248c1a46172306f982fcc176e1e8f1a0a482ee12a221f29f9dcdcec6db20ace9b9dc3004117a1fb3121d833a42dd21fcf0b978e52c3d720bd306138289c124e178704238591c10ae08a70bcb85fcc4b4208950bd985c2c15f1243b8b4487cf43f6638db0b72837942c6e1ff705ef8307c6716095118ed82c0c18fa177d0fbe8204c5fc23f1a98edc300479b616a104fa82a842d720c27156dc5e1c2dce0de715914f36e18022121102d8c60472a538db860085a24117a1fb31bf58c16c196a0ab50f5a82cdc1c1e088d05338799c1ace178705238251c198e0de7042b87d1c10ce0d27135885fb44b4216b905e985fcc112a093505828a16e14aa254a982dcdb345f35205b8f5c8bd2419f12f9b97a68dd8c67160c010f9e87ecc12a2241b1a8d85e042e321eb906138249c2f0e1647042b85e5c4b4217b30b498fc6c2c960afb040985df418fa0b031f5e8c26e2ca6209b85e985fca7e370bab04b58236c147609071e828352416e63cd305148bc4a6a3716891f0d8204c15f6164b05d58c86a7c3716890b5182dcc3e0e08cb06358c86e1a9217c905e4830041ba2215c920dc300464962c610f5c85ae42e3216a104a04dfae18021f3d045e8387c1bae0cf71f2e8eaac12a230eb192587ae42d7216a104a082a6459d6164b057d8204c2efa0c7d05818ad2a59d708bd048382dcc3fe626e317604c3ae10020c01045e87ecc2ea60c330fe982f4c3fde246b0b258292c175609071e828352416e60c910ff982e042fe626e30fe08215c16fa09410bc382a64184e1eb89235c30043e7a0a6b057d8204c2efa16a3063e82dcc11060c83068382c1c3e0e20a504a582d2c119616cb0b4d8352c18d60d49181582f4412813aab860087cf46d961753061982f4c3fde3bcb0b25829ac15f608130bbe85a8c18fa0b7304418320c1a0e0b070f838252c169608cb0b6585a6c2c760d4b06358a54c1a92082d052685f2460560941066c85ae4184e1787059382ee46b81302b840083504149e0b8105f88aa1419413bcb8fd98241c16e630b50ff98f4142fe60e11042b8595c2f0e094705a387b1c421936cb99258b1843d7220cb0b5c4cb2e13460813057d8592c1756090706a48c2d42d223d049065c3004117a0ad9066c8250415322b4b85be8cd2e182e26e30bc38312c132e0bb292a5cee2c1791394b8600822f419d20ae90b9785ebc10de1e6f065c82d9464970c271c518249a78971f471b318291c15b220889c25c22f43f661f131796836cc19b2179714c085ae2771726b1062887cc2671708010f9e8880c1c3a308b0b258292c1756090705b9879741a7a30b5056e8f4141a920a2906488c24c17020c7d0fe082c0c48fa3ebc9845c7cf412f60afb040987c8c2efa16a3063e82dcc1606088306838c54c129608dd056e87f742c762953045e87ecc19c62e130f8c87ae4184e0927069385e1c2c8e0947065382a5c10ae179706b38884c73e60af304718ccf413ea0cd9044682a14140621909cf9c96842f66165315f1487ce105a339c9f79c2eac12d608db051d8241c51e60b730f2e834f4616a0add1e8287c441a9128f3866e8a0143ea23e749fb9c20043e7a16bb0f5d836ec7dea164b04a585d2c19ba0a4b05d5828ec2f7609070f43859ac165609fb040985df46bf20c7d1a5a82d443ea220b90f818213417020d4905988362c2e822c849bd9c20043e7a09630b3182b8c566616bb0f5d836ec2c96094b0ba58292c1756096b0bdd8241c3fb60c870595827ec18fa0b73177c87974162220b90f888b70c17020d3106a48f5e43caa0c2104d44acce3e7a3c33063e823f43efa23d30b25824ac2fb60afb16d18797412ba317505b987d4412623db905888b3e2786717bb0fdd821ec2c96094b05a5835ac19b6163b0fd582c1c42263aa310d14af4e16fa25a1173148f4e120e326505b9879745fc925d38bdd87eec10f6164b04a582d2c15f60d6b066d858ec3f560b0704098f34e10021f3d0b5182dcc19ba2805069e8855411062a1297a9cb14c167a0cdd11014ed4e117a0b470fa385e1c148e0c17042b82e5c7e2139538fc88250252a7339d1e914c54e1a7a3e75059e8d18c109a0aa907168ced42c7632c305b94f14e51c627e09629c5aec7626173c9229ce66470a73ee912a44a14e180208bd19c082a34191a0b7d0b3a837d412812b93858c827e267270c0111498b84c2f460a750f8c87ae463020a2706938211c128e08e706b383734111a1e51104c48a4e15b21fd30f7a85ae42fda0c271449c5e1c1bcd30938f9e85df43efa2f13840982c2c4d4616fa9d89c7cf42ef60afb040985df477c52d138f7a82df26a273dad04b34944e3f9216ec9c89c5fcc4b420dd305d94844e3ea2373906a44b84e117a0b7d1f5e8858c182d2a13859087dd2642716930bd94884e2d121fb30f72837943ede28e31e21833642d722d390b824bf8e15861f43063e49f8e108e08e69df1c382c1b452be3845e87ecc2e7a0e1d137182df43e321eb906138249c2f0e1647042b85e5c69c526e38fd98305c1c2e178705238265c14ae34e392d085fcc17a60bb29471c7d1c6cc63a7d05238276441113763845e8331c2d8e37c30bc38291c184e0e170f5c85ae43e323ac094b1c331c6f8621638bc38336467812e638fe982eca6cc708bd05a387d1c2f0e0a47060b8389c66460b7c9a31c7cf410263e750bbe8213418fa2ab90f81858ec3c76094b0ba58341c1b0e3eb905b94b68e3e7a2abd0409835342cc608fd063e4868e1a7a1e5d05b98258c5009) (ReplayFast.packedGroup 6 0x39129cf7c2c44166129ef93c3824e44dde1ed50b4a826543eb126ef85f487fa412292aef8f528cbbe2fca1ed49177c5aec1b76164b0ba58241c13f63cf69477c2bec448e164b04b18337414760b2c93b7cbc5c1b153b6f848a87b5256df0bf51dd74cdbe4b0208bc91b7c7ecc182e0e170bc38291c132e0a5712d08a1bc2fe53e6f85c3825025cdf0afb04fd8592c2e960bab06dd8c54244df1659062c85e5258df091d06da85cf462ba08cc9437c2f4c1365306f97d78ec3c6d2d3faf9cc787d325f5f0ac31bd7c9e446d2d27af9da08d372775f1f8f1ed74aebe18da0cec99d7c7a24552e1e909ed7cd1dc1686258f1cd7496be16ca0c4e9cd7c7b3c635d29af8b4a87b52635f232f0ba187b0c19863aaf1d8789f22755f08010f9e82cd43c6e080f0f6f82afc76ae17db0fed8592c12961ebb0b7d834f42e7a0813066e82ccc47a5232f92e78d504745e16c305a78a9445cee17bb1dcb8592c2cb62157053b8da1a745f1f3d1be78b73c42ae1e5b06ad8252c2e961fdb04fd8204c492e1663047e8bdea6f9f1f3d0b5e836f476ae0dc30fed8252c1af52dcf853b82d5c6d2d25cf8f9e85aec3d7609bb06dd82eec2c96094b05a585d2c119608ab05d5825ac11d60d1b054d87fec120e1fcb0fed8321c1b960b2b04fd82d6c772e3b5704098855c761e0b6304b18598c2d8608fd06a6823342d1a0c2d0fe682dcc5b861e55070a82054142a3f8f040087a446f660d310f80833827f1f08010500824042eb20d4905c28b63c1351238f86b38251c1a4d2d8f8669828942fe1258f8baa8a63a731f22510b7d4a63e129e0b4f0f9e8823c3c9217b71dcb85f6c3fb60c3b173b8592c1296174b0fbe8241c2df61687117b4823e3d9e360f1d878d50414ee36969d87c7cf42d760dbb0b2585d2c2f7609fb1e3b4943e15f616fb0b258252c120e0c87058582dca6c1f08010f9e85b0c11fa1f7d19fb836c42f620a490b7682cec2e761f3b0b258252c169609070f5d85bec1076229699fbce7dc1a9a1fdb04a587aec6a822a069cfbc5a34557a36870b2587aec1b76090704a585d2c190e09fb117bc2c2c79ef378704094b3de3e7a173d0b5d87aec1b76164b04a585d2c2f7609070b9d8321c13f62a5104098258c2cc62f7b047e87df45b861f6d0f4e82dca7cef302119a04b9de3e7a17db0fed8592c129617bb0b7d8f1de18fa166304094d1de10021f3d050982bec2df61efb04fd837ec2c96094b05a585d2c11960a4b05d582a6c127617bb0ffd8241c3f961f2b0b358306c3fb6173b0b3d8366c1ab60dbb0b958d5041a7a173d066e82b74772e245712ab8ed5c59ae09550baa89f5c19ca0ae506fb878fc17120b81063e831b41a3a1fb50669823341a9a082d1e1b85bb42ffa1e4505784f0de10021f3d06fe8314c12f21e910698828847ed20c210592829924faf1f3d12eb823343f6a1e6d063e834a4131e364092ebc20043e7a3d571d6b836c42f62098f0b768931c16e53ad78f9e8cc5c1a92091305898944a59af2157040087cf43d9e0b731b4b831f41b6217b10fda85e4c2dd93b57840087cf4166a1f3506a64f55e3e7a1fb50f67831f24aaf080104808e95c5cae21578fb2823943da92e5786a48324410ea08cc9d2bc20042eaa094f06a4832441a5209c104664915e3e7a09bd06de8fe5c129e22469fcbc29cc14ee33169bcbc214c102a17449dcbc200413c217e10fa648e5e117a0c170b8b82df43dea0d429ccbc796414b2179498cbc20541a8921978b618252c2df60a129b4bca91c662e2ce71b434aa5e3ea20d30994bc7d8414712297869e8337416e616a3124bce994102538978b738379c14da081c904bc2c2c2cda0d4c978bc30943da5371786198c92a4e2f2b1705134ec5e649623fa958bc211c1b4d331796538bb9c6a2e2ce713b34d45e10021f3d0baa8b39c792228a71b6082194134a0afb0b7d8592c12961e7b0ffd8241c2cd61fdb06438c51c16e616a30f2e834f416160add0b6983524528e0b811af382564498d35e78f9e85e4c2cda0c7d1d3282dd42f053ee78f698362a5dcf0bab125389b9e17560c6b0b258232c15f61f0717c34b39e6db21f8e9a73c5bac13d6164b05a58241c3df60c1305098258c5f712767840087cf4792228a71b6082bec2df61efb0b258252c16960bab04b5828ec3d0e166b0fb58321c13d636a7063e8598c5b4e0d4904ae834f419ba22470b51838541616294705c0825642c722f23042985a441a312da78f9e82b741a7a1e5d112382e546c8e0d8b06c189b826d4f0ca315538bfec1a912aa784ae834f419ba398711234b29e2f7624471253c592c2d463f209453c2004628e22470b518797414260d3d057d85bec3df609fb056e8592c12960b4b0ba582b2c1756085b0bdd879ec3ff6166b0fed8321c1b960d9b06ad835241c2a0b0b14a382e04458e32c70b3182dd4478e09330bc18356416b2179491e3c9b1c16b2178304128db64123a166d1791835343e22082d0b70832824d8f16d30bca835642f0532c7926387cf2458f1f3d0f6a85ccc718e24c78bc9831f2718f166305ba859b4119a0d4d0f88820b46a8e17830b6983694178a0ca1048e85b826a8f0b591b6c8214c14c9294786488bc8a628f0cdd1bfd4851e3daa091505b887d126c8f0801046888c8c2e592a47859e8337478052247922382dcc6d822fe104834911e2f76087b0b2582d2c15f60b0717c3c304c6f0f096305b949e1e10020d390b1c82884470f096105c04f61e7dd20d391e2c82064122939878f2e834f415ba0d49070a8b2e25d0f3ee9069c4da1e1686329515038a944118617bb043d8592c169617db044382c1c4ba6096305718f00c16e61e5d069e8aaf474ca3d790fa6828a47c69350784d18204c16c6096306dc82dcc3cba0a15069e82de42d223d789503c7cf446f609630b3182b8c4ff63341043d82d2c160e0b730f2e8ad725ff70add1bfdc31741a7927fb97bd823f43efa2e6511e948fee11b216b89efdc22f4184e324b0bc387f4c4d9929fb8f2182df263f708bd066385b1c3d8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94b0b555b446673e59e0a688c5a241c462f8105f78305c142e0e170bc38211c148e0b470f9387e9c154e16c7052b89684a0220be5310885ca4d4220bc8ad08c907c3eb16a119dc583144126a0d050f7c58846126a5c113e08cce7c6c815c118b4482eac3f56164b05a585bac1a963ee9069c827a414aa3bfd04fc540462d121ed511f08596c12b60d5b0fcc8592c1696174b052582eac13d609fb1f748304c1a720c6304f4997846c8217c905e4829543fa20a84b2f0c5a242e52272105e4567866c820bab0b258596c3daa61e1853487b3a83c3359104005fb86f34208690634829a42cd208d504a7820043e7a7b6105b487da43eae1e7704d7831bc1a022dd105d5831ac2c9608cb0be58206c2fb616bb057d8221c3e0e0979040987a4412c60b7318ba82c2c3e9a08cd0fe6859b43c797b618400915843c6e080f055f85efc16020c8112008592c2fb60afb1dab8204c12c63174a2b0c7b3ca2c179618b5c88fec3f320a25056f5c5862c960baaa8b0c253ce4c20a3d06679e984142616fb04a587f6c772e6ba0a330c8dbc5f017a61b5d0820041bc217e12c305c986d8c21f3d054e85a74133a6cc10f1e5b18610026ba106f085f849f420a13062e961863e7a3b970bed830ec5cee164b0ba587df488021687058553e8615f616fb0b258252c88021fdb0f2e8ee5ad7430a7725d0c352417561fab06358bb9c2c960b4b046582bec110e087b0f838b8f28b432fe30f9e5e6861002341f1baf9d2843d02098106d882ec418920a49215085d54163a0c5d0f9e85cf43d763b0f117789e4412961f7d064382c2a85430c5d058e9728611126ca18b9e932865b221eaaba50c20043e7a46c10f4483624171217890be482574b3820d8105b485da411d20cd706bb834bc3e5e0daf0fd7829bc11021ebd05de8da5c2d761ebb04dd836ec45de164b04a582d2c2e9608730ff983854185608db051d824ec2cd6089b0b9d8321c3d5609eb05bd827ec7dea0b0b050982d8c2d260b4339105288611c20a88b910c28ccab824c2105fa8370af8431f090544836943fe14c218b4487e94147209c306b082b44163a0d710444834a43de20e110fba831b4113a08ed0fc6824b411ba6dc10bc382d1c132e17b3071a896843e6216570fe88251c3d8e0bc8b6e0c7ecc10ae209b1c4b557062d4a0d6504179e70612e20d44ace0d2b046d2e51c105a189e42a3831f3d1b4b8c1bc761e22ef13c8823f43efa16c3070a8cfda8d832fff396087b7c157e4ac19bef8f47ae5831f3d3c6082a74133a09af1aa09b3064f221ebb1d878252c11fa1fdb06a65e30610021f3d302082da42ed21f690fab824bc1a021ebd05de8da5c2d761ebb04dd836ec177622ef0b258252c1696174b0465821cc3cba0bab04b5824ec3f960c1b0fed85cec190e1eab04f582dec165609fb05ad8fbd41a9221b9050982b74a4820a3306e19a904675e2c6ead20c369464fd6a4185b083034e4831e910466549063f4a0a3906b087a44119a1f4d061682c74d0821e550505826a412122baeb420c2c2c3daa176d045482222c0835d010bb287d9411ca0ce50572820dc146e17f7041f828fc127e1e733d80976042ede1fa5126f8c08461bd5d818bec9da041b4a1ed5186f8356c2c96174b047582a6c3ff609fb040982d8c2cc60cd307128289417e21758bb40c597cf5026a80b340c592c2d763d1ebd40c2d0c4f223d1eb540c7e5411b21f3d1e8f87aec17763b0f13c88252c11960cfd060d82d6c12f22157040f85e942d3e0b19068a822e4184e0e270bc38291c198e08570433896844d620934bd80c31943daa30df06ad8592c2e9617bb04fd8cd0414255d01840087cf49802306f1b4b85aec3d7609bb1d8789e4445de164b04a582d2c11fa1f7d05a185b0c10e61e5d052582eac3f961fdb0f558cfdc7dea0d49046685d54142a37b30f4882d0475914c018400827842fc270011e8f510061476090705b98258c19ba0b2cb800c7cf4761e22ef065e8797467b92fff840085a944dfe0a810b40837842fc216490f248e7fc16ca16d69cffcbbfc3cba3b970fed8865c5ced2eff9bf78a9447bdd26ff903f8a9fc61be164b05d5825ac11d60a9b0bdd87fec4efe3b7f04978597c49be16650bb749dfe3cca1f5e9dbfc352415ba369706dd85d2c13f60a13040982d8c12c61663173f87994145d2e7f99a08a94415a60b651e7d4a9fe3cca095e993fc20043e7a17690474824bc135e0d490b4a837c41849207f840082d941aca2ebf06c0824bc135e082f186f8da5c2c960bbb117782eac1196081506a482d6c535d2ebf925f8c37c47be164b05a18292c2f762cdf0f7785dbc6f5d24bf840087cf4166a17350f9a87b7c157e0b0106408267c6fbe2a47141f879743fba3fef04b18c5d416e6169506f88241c1a0e164b04a585f2c2cb617db06b587b542e9a09a90bf287d443d21283f9dab834f42fb60add17efc592c480137df8f5d88bbc12961e5d0fed8ed5a47bf1f3d186f8592c149617bb166f87bbc2ede0d6f1b4b8c1bc45de3b0f13c887974102a1f93047e8cfda59bf3ee9146f8937e42ae2a5119304a37e4a922f5e986fc596c2d76215717afcd5046d2d375f8f9e85ef43f7a0913068982c4c12e60d730bdb8263c157a09bd148f8c17a42bf080104ae87f9412e217450f8d8326c2c960b4b052582a6c3cd6331f0694832441701305f95cf8817e2e3a0c5d1e8f836d43d76369f0fb64ae7e553e339f84ae8a67a473f0c01045e87ae42d720ad9066c890b2533f0b1d06b8887c419da1ebb1b4fc252c2e75269f998f82e02753f289305334aa7e7a3e16bb04dd836ec2c960b4b0ba58292c17561eab05bd827ec6c820a1306e187e947dd23ac8998fc596417e209249e8fc317460e12d1f86f8838926a3f1ea705d387e143e49291f8f8e831941166080706038592c16960bab04dd82cf42e7a0add04ae83522683f0c5d15b74907e16c6099506688d91c3eea172c9ff7c204c47720e2c9bf7c5eec10f6164b05a582bec160e3cf69ef7ca3bc14252def8fd987e5c2cae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1773160a552a615f61efb0b2582d2c149609eb0b6d9d8a2e1531f3d0b7582bec815309390f418304abe531f3d16e88920c17561e8330e459ca63e7a08a304858382c18fa17bb0fdd821ec14f6164b04a582d2c11960a6b0b758596c18b61fab0fa5834e412722dd13894da2243da95129a718998a41b462157053185dec9c5352f105b95d8a64f0e7229049c598a63e7a0c7d380485eec1426164b34e45c8a610021f3d060c82ff441a20b80ae14c5a243fa2165505e487c54126964298f5d958c41b75782984a587dec1b45682987058342c142609fb169185d2c1ab60dbb22b887b529f9327e30ba35df26b8e20800abe4c241c2e7a0b3d21e482dcc54721ea90605947c467220ab2a1e4c5a2c15160c1312a8832ca9b9308c33ec45d7267de20d48aae4c5aecfd922548a2e4cbe04191979c984958c0846fe169c98bbd8368a93932b2117c05c7262f5a16510558587262c9616eb049c5fb262c960a4b1fb45bb263e7a1efd0451834e4bde2164b0b755eb2610021f3d07059732416d20c6f069c82dcca5e216eaae64d0324127216eb04f58592c16960bab0483826ec16e61ecf0b2e8d9043d527f50a064c20043e7a1e830bfc905241a7216eb0f758592c12960bab047582fac13b60a3b047d8241c18361f7b0bb182dcc157a71491b2085a543d520aa90fac822849c91714984ae838a4c6e20da2a0a4c7cf43dfa7d892b2487b3a9c93092d042687a32ac93080136c49be241a92095d0614921241b460be9262485c8444de17091c818216a9893080105c08292c3c96164b04a582aac19566308a424c5dec3ef6164b04a5822ac10b616ab32445be2610020bab0bd587eac2c96094b05a582aac19560c5b06a5889bc17021ec131845f62657a21f3caec4c2d2c10f56d898f54822a4163a558986449328416794589840087cf415f616fb0f7d827ec2c96094b05a585d2c149608ab05d58216c2f7609070b3587aac13d60dbb069c824e46a820b693e8499c24d2126889110a87b3c7592648986a4889bc18526308ac44c7a442e9968898400834f43d520d49113782e043d820ac106945bc2610020b31069882b04f8e167098f9e85edc10920b731ccb831f43dfa0dfd308458c262e121fc50ff85f42613160b95069e82cf4d21222b9058e82d5a8a1316b106468aa444d6169098400836c417621709053b5842614ba250ea084c7aa43db97e09840087cf416d22549063e834f42f761fbb043d829ec12ba164b04a582d2c119616eb05cd8596c1ad61fab0fa5824e43daa0d49137782e041a42172104d45c02610021f3d057d87bec2c960b4b0bdd827ac18fa0b69069c59fc63e7a0ca3050982bec2df61efb04fd8592c12960b4b0ba58276c2f361fdb04f58356c131a0d390f6a82ff41032174d051482452a3e3095b0f7d87b5412160a12af78c7cf42f76090705b98855c49be095b0f7e82d2c13d60d38a578c7cf450425970a978c592c120d62f18f9e895246a825771063e8328c142624df057d85bec3df6164b04a582d2c13b609070fed827ac131a0b73069c8797417fa0d4cabb8c5eec10f6164b05a58596c15f60b0710ab8bee414256371869c879e413d60db905a582fe43df60c12aab8c37a42fca0b44a2b8c7aa416797971853683072b2e316eb0b2d85dec15f60d390f6a8284c18f20da2af38c7db411e20c74a738c2eac2f56164b04a585aec19761edd059e5a9c612a60b7ca538c24d4112a17f2a938cb7bc16f96271862c82e0284e30c5938d85f1c61a420b80ae38c2184470d6c71849582bec1a620a2d0609591c62d8e0a47070b8cdbc6ec56871840087d041c3170718400824e43e821638a038c200414d2533131589fb8413460b6506b28799417de0c5f056f8857ca362364105d585eac3f56164b04a582d2c2dd60b9b0b2d85a6c1a962e870f6a8cc7ce36326ef05c0546c615ba2d1f054d85a6c1336164b04a585d2c2dd60b9b0b2d8792c15d61ed51f749c544d9225d90b158d5cc42c960a4b05d582a6cc9622d1f0f3282b7ac96336412458938c43daa1fe53998522c6182a1ed504ad82d2c13d60b6506b282fbc18be0de9174355cc62cb6177b057d87b5414260da30bf29ccc61aca0c5ea998d15441afe65d133e8887c46c820bab0fd58592c169616eb0b2d85dec15f60d4b0f6a8284c1b460c7935188ba1c1c460beea718c796c1ab6563184a585d2c3ef609fb06d18284ad463089d21188592c175621f11b20508c62dd6165b0bbd82bec3daa0a1306d18305418f236410bd587eac12960b4b0b4d8352c5d0e0bef3cb08349c7bf6094706b38ce02cfa316bb0f5d836ec1776164b04a585d2c11960bab0fbd827ec16b63641050987b54182a0da2b2e8c5ca415ba7ad13fa885aec3d760dbb0b258252c2e960a4b0fbd827ec14260da3071182fbc7dd25f50bd68dfd442d760dbb0b2585d2c14960a9b04fd8b47c18260adf3fa887aec1b76094b0ba587dec13f60a1306d185ee4a6a25f513ea882fbafea30b1d059e57d4613760dbb05dd82d2c2e9608cb04f5827ec16b60d390509831e43da953519f7482fbca4a27d5186319e584760a0c2705dc85e1c164d655185dc87c128aa37ee10f918268c113e205f3f285c5461002176136488a7bc17017e51a6889d14417de6651334082eacf8216651b34082a6c5a3e0adf044e830cc64967960a928c5a2451c6376305e48ee2c113a0c33120d5d146a1221e89056e9a1447dd2668105255a146df221ed50b2d8256c2c960b4b052587aac75916f9184009b244bb2216eb0f75827ac2c96094b05a58292c1136179b04ad82e044dde2146aec8c200412720d3927488592c1496096b04758236c14760b810f6089bbc2f36094b0b5585c241be25a10a748c200415560b9b057d824544dde0c1304a282e0416c617090f25837c412960ceb0fac5b24613e208d104d4825ac2c960aab0b7582e6c2e120d393848c25141229509184009b444673e364105d587eac2c960b4b055585bac17360d4b048a8fba412720d3904a289bbc2e127d118b9082e02ba23) (ReplayFast.packedGroup 6 0x8d306e18304ac20b1ed50f458204c1b461f1104ae8afa2ec0b0df90bb15581643e216bb3a028592c149623a8b502c5c7416c257f8b902c5cf4167a0d5d1994508163e3a33413dcc96062d80b33930b8f530162d161edcba02c20042d7609bb06dd8592c1696174b052587aac16560b3134fc824443f920b81049085c22eff351f92bfcc5cf44c720e290f5582cc416960d2aa5fcc29dc3f4a6908a9fcc36942f4a0a9ea1fcc200419120a8904909c7a29bf30cdd051682dcc12160812a2fcda7e41912224906955a7e61b5a0d30a4fcc35c4163a0a88a8fcc5aec1b76164b0ba58292c165676f8a77cc382c51d176f9869882cc48e320e2936505ebe63e520d5138f487c2295f3096306b182742a5f317cd3f7058be62d7609bb06dd8592c1696174b045587aac16560b310fe49f082b1f30ae306c55a3e62cba299ea47cc5eec10f60a7b0b2582d2c11960aab0fd587d2ca3d17779a2d085eec10f67e390b2582d2c2d761fab058385cf443e23aa8a1bcc253c199e2dd0aebcc2974b3316d7986189c7229af30d15058c87b12aaf30c89131c832a41a917979867a822b2b2f309cf33dc859dc2c9e0acf273c87ecc17e60db705db90ee29cf316893e3c87b243e6e6a790bc3821b490f16a7985a38265ce9720e351900589e6175a4279867a83232f8f30c0106a787d3c7cba086d243c85e1c14ce0a8d06469a1e62cea2098a43cc22f4182e085712d0912e42f2e164704b382a34191a0a75168959ee6180208bd065a82ad417be09bf05df8367ca572088ca1dcc5a3cbb52097eaedcccdec2fe56db98b44822f43fa609d904a187b642fda0c1d06d48382293730c01045e95ae4e97225a106258215c4dc61787061390ce2ad730c01045e8265cb6721796ad5cc30c419616ab9870182df295730c471f08982e2a5730a6704b385e1c2c8e08570bcb932e64b4278b8ba5cc5ecce5d244b8b25cc791c128144b9b39c822f2f1731fb305d985ecc17a61e530bf9542e63fa63b9cb05cc22f4170e1e470bc38251c132e0d17310c85ecace730bb30bd987f4cd4e15b398bc38591c182e0927219c54ce667024169064650ce63d7236610b5c574e616c60cd11e91534e618021689045e832d4156a0b37070787cfc111a086d19208299c14a22010bf1cc5eec10f6164b05a585aec3f562ac2b31cc7cf4167a16bb0f5d836ec2c96094b0ba582eac12761e870fe5859ac18361f5b0b9d85fec13f60c6d2aec91f64d9b20c7d0b818204c3d460b7305299f364172a0d490b2e979c4a33147d9840087cf43caa0a15060a82dccf9b22f7b0bbe87df419fa08fd06bc8af0415d955d98b5d87aec2c96094b05f58241c3d0e0c87232c836e2c3b31f3d0bf29b36418fa1703040987a8c16e67cd904aa82e543d2a0d490bc28597419e20d45053c834a2f9b31f3d0b8189912d9b31f3d0bbe833f412f154d984278273c2d9e174f05678313c2cee0d4f0bab87d3c16ca086d24ac57d66c552097eb7acc20043e7a0b690fb4834046f8147598f5182c2af6b30c150b88879e2d6b308010f9e87a0413020db105d8831f4111239030bdd53566164e0ca732a85556652460b28b2acc5e1c2c8e0b8704938b822d2b31ea310dc52566fcb271598b5887ac43fa20bd118485f966168e1f470bc38291c170e0c17071388e7a8cb35a590f9e5e9664d622080ad2cdf16410261ea30bbe82dcc18fa0d9513225f1663e7a0ae30b818358c18fa0b730fbe82974142a0b0aac2cc5eec10f6164b05a585aec58a60b072c745fe663f660c27071385e1c148e085704338968494e17b998f9e8284c18260e0b04518202c2e7a0c7d04dd82a0c16966598a6ccc21cc2d463ec3050959666180e1f32a2ccc2bec69b209faacccc7cf485d20b3d2f4c8a362a33308010f76834a42d820c74af4cc592c15b60afb068682434182617b50b4185a2cfb116a998b9e8f30c2d761ebb04dd8284c1826164b04a582d2c127617bb048387d6c2e7616db0636820043e7a24c1398c831f414c60b730b518202c3eda0ced04e0831d28e330801048887f24170209210f845cc663e7a16fd057e87db286330c010b4487ec410e20c7105389f064167a08dd044e859dc1b4a1fa504fb87ddc51b236d90b2585c3c15f60c3306098207418c617e70fca8236418620a470b5382a12a4334f690f5c588663ca6095329385f0667e120cf70b3b85e943f4a16f70fbb834541c4663e8ac0cc7cf4af92164b057d8201c14260c130559832cc15fa0a832cb45dfa63d5651e8abf4c2aac3d5647e98b259efa6169609bb146c5afa6120e303d06ca82dcaa7d30b190b6258fa61b4a17a50fd2827dc2dee1f77058c85b141b4e0847051382364117169e99d4f87fb293d3087334145c7a619820b80a8f4ceb24779161e986b88352283d3173d059e829742cba28e90b25824ac15f66c7106988304cd5d316a9297452ba616fa72e98f2989b8aa5d3168b27388352285d316bb04dd836ec2c960b4b0ba585eec2db609fb16605e3a61c0629faac74c5cf456520b3ca474c2bec13f63cc30b2585d2c14ba165d06dd8e9629ed30c990f6c82df2aed3080111789b5a475a20907058387c1c2c960b4b0465824ac1a960c6b17b85b5a610020afb06fd8592c11960a4b05d58cbc2b2d31f3d063e9f6242f76168b1901585a62d760b3ca0b4c250c16f97e69aae491ea4f392164b3f5482cc4e1520a1306098328c2d46094d3ec485a2c1a7962698b7a85f4450817c69865185a8c59a16c69840087cf415f61efb0b2582d2c149617bb04f585b6cef9209392a54831f412b20b8305c082ed47b0177a99fd78284aaf530a131cc785d328f530801052582eac7ed279c9059890ea41a6163a9841885ac2875339ef0f8888142bb5308bd04be87a3c147e0dbf0b7f98aa28b5317bb0b25824aab3530d49068587aa43da971a985b98368c120e164b0bbd5faa615f61efb0b2582d2c149609eb069c9bc2412717aa98bd182df2b5531fb3042b8795c7b7572a9867a94aa6175a170cb154c22f43f660923069182c8c2e46))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c050b45822ecf0ca67290b259c2a2c96b1fad225ac33d418622748ac5ac598cce527864a45ac22f43f661f130449836ca816b083106ee822b2be6b0cf534f497a529e6b089d2d6a91b549daa5b350fd290a92b66b5ed5361a94b54136e0a8f0bd7826fc3dfe17ff046f9ba54bd2a1f7f0f9e82c742cba0d7110f88e6648b3216bb0f5d826ec2c96094b05a582eac127617bb048385cec1b961eab06368c4e419da4d550fbe85e94761e080b3a6a5b0d618021689045e87ecc2dca0de50b1b87fdc2e5e0bdf0b1f82cfc3cbe6e952f4a87f7cd7aa086d19c082a34191a16750f7a827d44c416bd58f9e85f7cf34236970b518268c194616bb13c88307c2c962f7b0571830ac147617bb048382c0c190635f91e6d9afa43f820ad0af6ac27bc3ede52d4a76ac3194854a5a950439941528dab0d2f06d794b52b5ab0d3f05ff94b5295ab56c50b1c5cb5610e65394a96ad54542ce60873282a93954eeaa17a53a6ac7cf4163a165d06b8887c42d761ebb0b258252c1276173b0bfd831b4d1f208ed04fe8294aeeab21f10b5d87aec1376164b04a582d2c14960bab049d85cec1b961eab06368e14c9aab0801058e859741ae251e92e50823b411824955861082382e2ab0c331f2e8cd2c649661e4bf2ad21e4bcab269106465b95619561ff0a72ac20041ad20cd706bb87cbc3f5e0a6f0440828bc7cba0c3319258cd2cc3ca0dcf0fd2887c42d7609bb0b2582d2c11561eab0ff8835c4163a0888a82ac20043e7a1f1d063294e5416d21769068082204e72a1ec30b1c90f2413d62d91059e5ce56a12a21f0a9cad5654167a173d2c0c8262c1252334114a887b52ab2b16bb04dd836ec2c960b4b0ba585eec180e09fb19a0832cc19160c12af4ac7eb484f16e9585338359c2f0e094705c38305c1a4e61e4ad4ac7c7418ca2d23264a90c542d76164b0bdd8241c66825314a64ac20041a020881284a85cf45472164b0f6582aace12b08e1131c542562d7609bb0b2582d2c11560dcb0f5587fc411c20c88b38ac7b0c2c7216eb04f58592c169609bb2be454c56f7320b72b18accea414cd43158f8e831945a46173d21028357467a155158f9e94994c78a5914bc8ac21b450a559158f9e92d94a22a0d6929b254456117a5ce52c0a920543fae0b1d0b2e835c443e20c330b5d87aec6496334b0b258252c3d7216b9049d8241c2e761ed9063682dcc16fa0ced064c8214c2fad581586009b994117948159f2e93f94145e09f706b8926e4153e53f92a5253f96117a0c3319258cd2ce3ca0b1d0b2e835c443e21eb90b5d87aec2d72164b04a587b64127609070b9d82df418da0b73064c833b410a616f6b8f2c7cf4edca5364b0f2c3004117a7ee58f5c85ae43db216d912165db9610021f3d05b4823a4bd0a0d7110f88b8243d76082f04a585e9411360d44ae72da994c1ca48e52c7287e94c8ca0d7735d2828bab1cb0b6f0fbb9ae9291cb0cd70f6b87e94e74960e5840087cf4b6ca646505b4823a4105e0d7110f887f94b4ca0d44adb2c7e942f4a0d6ea5b2c7cf43f5e5365858e859741ae221f122cc85aec3d76164b04a5824ec2f7609070b9d831b416e60ced0bc98202cef8a0c7cbf32c265ccab21796b732c32d4156a0d5f0446830cc14ce38a304b35699640421ebab532c7cbc19de1fa53232549962d1208bd0fd987c4c11260a93063b85e3cca4a16deb232df294c54a4fa4bc32c2dcc120e0b070b2582d2c15f6087b15289c2a414266ec93ec453e96c74a53a539d292e94854a0b6f06f79ae96186643a4a5d2d0a943eed73a5a15287b5aa74b42a5067758e96854a0d6ea1d2c5a24834a0db3265c9189412a60c57052b87bd463f60847052382f2417ce1ee706049e5c2834b16890fd98265c2f0e0cc7042b9729417920bdd0bf987fcc16e609070b2585aec43e162a585e790a9648a621f0be52c25c4a9495ca58b448331c712e0c0905e45529643e216bb0f5d8592c12960d1b04838226c2f0a379705b9502962e1217c50f6a57c969b8a16a50fd2836948e4a5b24b392c388c13dd472587118373cff895b25a01285a24117a1fb3289287c4c11260a930f79831dc2f1e16df044e994961b6609970bc38331c174e0bc9042a8c20aa24b7fc506d787ebc1b9e0a2f3712c2274db894e25845e879f412fa0bb727e251896117a0953257456896180208bd067482ba41c5e3717055c508962d120cc705e385ea417914c258b448331c174e0bc9042a82a92f04b0c27049385e1c2c8e08570bcb896843d65402586979ff1643e20b1d23e25bf16106a09c4a7e2c7a3cbeb177c58f9e8204c2e060a12a3e2c5aec1b76164b0ba58292c165623a93b7c58f1612260b13347c5f716113a0e2336e2c30cc762d4dc5840087cf4ac0a0d6905b485da43ed208e906bb834bc18de0a6f044087af4177a7ac506b0828e4ad8b09eb05a5826ec43e17ac586e793a14163a2d2333429a914c28a16bb0f5d826ec1776164b04a582d2c1196085b049d823ec120e2a39060d8321c16f60b5b063682dccf6b20e150be787b54b68a0a1304058a67ab68b0b4305718370c161676050b498364c16c6082f0bca8259416320dc50f5c8309c144e1787042387a9c1b4e084526bc585162e7a0b3d3902838a454720d070b258252c12560cbb0498828b43db96a4586098204c168644450b9e838a412520d5d04ae8a8e4e352164b040d879e2888b16bb0f5d826ec1776164b04a582d2c11961ffb04838306c11361eab05bd8301c16b60b733dac8370c1c2a080b0be787b54168a08b304178274c104a0965058c834541b8a08890f5c859c4184e0a270bc38211c3d4e0da7042294fa2bd0b1fe524dc820ba9d0b0873058e9ea14cd0b0b61317c9a812f50b6705344285cf4167a0e2904c585a2c19ba1ed50b2d8356c2c96174b06158286c1656080504e8824c2d10b1ebb06dd82eec1296174b0465859ac18361f7b04fd82d6cf6b26104b382c795414520929041485cf479865ca10b5d826ec1b76164b05a585d2c185608ab054d82dec16561ff104988289495f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93b048387cac2e7609eb04fd832f418da0b7306098284c1ac60afd0f7e85bf43c720aed0fac8280415e1569d86678d5043f4a2548bd4ec2e242f127c9cb54ec305c10ae2f811fd054a7613660db3062591982f93b165d354c572769c5216bab64ec5bac13d6164b05a58241c13761efb39028304ad13b1f3d2cb4831f418262fe10bdd502762c96168b1a6057c763e7a17bd0fde8384c12260d13058985c4c12e60d73043b8263c171e166f069f821fc17fe1fff055e826f418e616733ad695bb4efda701d2ed690472e23b0cc7042b976e4712d411d8f67958742f927c6d2f9285c749599561d84008352417561fab39d68592c16965971055585bac1736165b057d8352c77020d39049c87b544dde091505c0825142e421708b80ec7a24db5a5dad307687b3affdb1e5522c48304cf5920a12bbf6db6b4d3da1ecf0fd28fba41496164b17c082aac2cb616bb057d8305c1c2e173d059e85e1c148e085d04e385b1c4d6247ccb4f6c7b3c7dd20d610bb08352c16961fab06a485f2495994eed841885e1c844956edb6d6976b43d9e7e6d0f44983b47dd20a4b0f258592c1296089d0b5d85a6c167a08dd0f5482b745a3e0cff056f833d4bd2a0c3316ae8299ac1db080122e6985b42c960a4b047d995b416961f9b04ad826ec3df61ed5059e8304c15ba0ca90bb1832241356174b06f5834e484e20938b2b6c20043d5609eb0544832241a7209390f609f442c2db0aab0b5d88422fcdb6fad3e368d904175673ad0b2582aac2dd60b9b0b2d82becb2e20a89069c87b5477027090be36c2004d0da0b4b06a587aac13d60a890644824e43ce27d10b436c256c13761efb0b9e8304c142609293d6487b52df5b3ee906b085d841a960b4b0fd59aeb2f75b17c92f9292eb2d75b0d4925d6c5f24d21973ad85d58592c2dd60d3937c4824e2bb5b1fa50f675b6b6163a1ecea6d6c5f24be4975ad85f791ab43d9d65ad85258352c2c960b4b0b5d87eaceb9171ad8f5c85ae4f1d20bb2a0d6c30046cc208bcaf56c2a6c2d36164b04a585aec2f5675c8a356d22b42d4a0da53ee282b7a955b089d255c926e2a55b08bd2b669b2b43d724f690b5c5b2b6184e0e270bc38291c198e1f4717e15e2b6126a17d30b8a85fca915b68f905b2974b2a15b7b2d06a482eac3f56164b05a5824ac15560d4b059890fe4d3f17b2da19682cf4ab120dbb0f9485d2c165669f8a196c32a42d5245f8ae96da7341c46592ca696c5aec1376164b05a58292c175677e8ac96c2c74ec5a7e2d3896c22743f5a0cf51f2e95432fc5b0cff203885a54dc4a0adebb16c20041a920bab0bd587eac2c96094b05a582aac167616bb057d833ac2d360c5b065d8352c167a0c1333e6833fc80e20b630bca9ff3419120925051085d62ff9b080105f882e0477620909046082bb2cf9b17cd260251f362d1217290f5482b7419520bc90f6a833fc11120be52b66859c41afe0b291dc083144113d45cd8f54822a4ab1159cd9dd082002d39b0a3513588331c2d8e178705238309c188e0e1719b788e7aed9b39510f6a55b36182e0e172366c5e1c148e0b470b638bf0a959b1f3d348682d0cc78a5ccca166c21b49a997ccd84ee85fcab99b08010f9e979341ad20b690bb48335c1aee0d2f0f97836bc3f5e0a6f21a6832bc12ba574d3ba68388c1b9d774d8fd2858e2ae9b16eb04f58d39c2c960b4b045d826ec3df60d3d26028304a869b086d26a68373c3f4a4ad4a6a6c300455820c17070b8345c2f0e0a4704a382d1c2d8e1e471358905363d623c413386579362d1208bd3baa87e94ce4a6f8d2fc693e3410da0e2305e18208c3ede17ef06f782f3c19de0b7d060b8385c1a2e178705238251c168e16c70f2382f244d62748d04b78fc2443e15f8d871187ddadf1b0e230f6b53e362d1208bd071182f0c10461f6f0bf7837bc179e0cef05be8305c142e0e17068b85e1c108e0a4704a382d1c15ce16c70bb38791c179226b106c682bbc12ba568d13c885bbc3f5a0cf5205a55a362e7a4a8d04b79d2343f5a600d0b7752a367702169104d182becef52164b05258276c514e098cba46c30043d6216b10fc8837441281588d843685c34911b0a670f3385e1c148e0cc70fa38808abe1b0b4704cb89f841c6a09b2ab86c7ac4ce1b085104a051c362ca227e1041a833e2d61b168917c08305c1c2e1787052382d1c2d8e4509041882f22ea1b62750b4455436191a0a6706b385e1c128e7cf4b486d47d42d4a08010f9e9e0343e3a560d05b485da418de67152306558363e7a63c520ba5183610021f3d05b4823a41a02088106e782594105e09710ff2835141136094b04e585aac3d767094bc06dc7d4801a480cb406c2d941b9d480d85b28373cc6e9500d85b2827bac01b3697057750036854a08010f9e82da42ed208e905de835943cca082f051787f94ab821f1b044d8592c12960a9b0ffd87bac3cb61ebb051c87b543d2a2a39066985cf41a120924b8fad8f143e7951f58f9e93cd41b4a63c5237a57bd6180208bd0f5c85ae43e3217191d3051bd6113a7075253a98dd2d5eb5e95257ac299c1ace178704a382e1cf9eb0c17069388e7ad9eb1f3d043987a5419ba22ef3e6c85df45ef558f5b43c82a32d1eb08bd05338259c1ace17870b238251c118e16e706f38305c10ae17970693829b44b421eb90b5c9b6e4d57217b2b1bac87c4733216bb0f5d826ec2c96094b05a582eac1276173b06e587aac18da4d54b8bac5a243f5a62752f4a505d63e3a5a750b5d956542c962a39169185eec120e2c5d298a569d63e3a72d5218a529d610020d010440991d2c4eb0a670f3385e1c148e0cc70fa382f244d6263a8b23ac87c413760b4b06e587aac11c249f8b83ac20043e7a42a505b485da41a5e0daf0fd7829bc1a021ebd10f885aec3d7609bb0b258252c1696093b0b3587d6c2e7609eb0636858e43d8676b52f4a85abc163a165d06b8833b411da0c753a508793410160d290ff29d352ed6b0a6704b385e1c2c8e08570bcb82c742cba0d71067689684642542b593589c722f96b) (ReplayFast.packedGroup 6 0x16512031c345457257fa386d28253abf470c2711fd5be8e2f4a1f7110ab82a244492095aa3d1df7745c127e6506138c92c2f0e17d304199b3f4d5397da39ee093562bb470829048a5b68ee27a0e1d22d182524125e523ca2d1d24f4ad3a46fd38d182c74159d71a3860095bf4858616a50fd282e94134a47c305c699f0c2d9e167704e785d3c1a9e17570f278593c119e0c332c918794c18ba7ddd067a9ddf4f2465f230bc38265cee46727d0b788211c12820be705049b48abe471fb3042b9f3346ab97723860085f74138e1fe704cb85d74e4fa084705f389ac457226d23050485e4412816d23ab3e830745f020a6d048b8591c13cd7923b7be85a22b24754233eee833d4eefa529d04cb8365c2f0e08470b738379c1b4e0c010b448d57414da0c5d046e83774183a0d3d05e48282474e20b1504a08293c2d3209c4aa11c30042d127ddd067a9ddf4a53a09970bc385b9c1bce355d053683774183a0bc9050485bc4128167c393c897d0a8f8771c312e8835242e5216890b67859dc139e174f06a785d5c3e9e164f04369040ceefa0bc91358829443d6169c3b6bc9daf4190971c386a7859dc2d9e09cf0ba785d5cdd871f4f3a818293aed870a0906ec82a92cd870ba70bd385e1c108e0997393e52b0e117a1fb3049185c8c732142c392a49c80ce3fa0d49220183004117a7443065a82ad4166e0e0f05ef9fd0cfcd25f4337a185d3afe87588d0f9f57d0e2f9a3696b7a1c7cf48a861fdd21219e194172a67f139a18304c14c65702b9a1c7cf415f61efb38048592c16960a630f43827ac1b160d83049c5150e10020d3d0b6e832a43d527865317891ff42d4651f1385485c2414260b4b0b2585bec13d609db04a5834e4131a1fcb0f6087a44ef51424384398382c1a167fed19d08284ae8870c010b4487eccf60665830f72837942c6e1ff70b1f82cfcab061fad061890e0c194e0aa70bc38211c168e0a670fc38285c19621f9104a085bd48b914383864285c1418c61f9906098934412715583946f87f7acb076e83258196c0cfa06518304b49acf4fd055183bf4187eb419ea4e82bf41ca37cbd070b1d04675ba0e163a16cea741d4a0c18a246830f5859a0e2d62468385a387d1c2f0e0a47060b8799c8b915283ba869ac34191942838f898224c13655c83845e87ecc1a46172306425520e180223010b445120e198e70830bc387e44168e1eb0b841c3004198e16c70bc38291c168e0c470b5885f4412815703863e9f82451a217babd81dac0cb6070b1d0b3b5ac0ee6064b03858e8273ae6071fb3218198c0e17e64e24a181d740cfa070b1d0bab5740e9a060b1d06a75340e8c06750384369540e820627e113588331c2d8e178705239c40e14ce0c47070b9980a82070b470fa385e1c148e0b87060b8799ccc072f8114295180e163a1f4ebd01c34e4b4070939040c87fa446217203b6de8adc41a72164b0bf482bece1520c1305098ee043d465ffca201c2c74149d7803861885ac4168e1f470bc38291c182e1e6717c097a52bffb7d890f4592bc29ffb50b905d95dff6153e17e905f488c428ffb0aab0b5587aac1356164b04a582d2c2e960a4b0bdd87dac2f36095b0f7d947c41bd61ed50609834e44dde3d871ca05c7f617560c6b0b258232c15f61f0706099f4f4142576fd861882ac2adfb0b1d042759bf618a20cf8a37ec7a242f9256bd0b5287e94174a09a50b2e82b3c109e16773c7e5b3f6117a1fb3060b8215c16fa0d530bf95e3f62e9e168906a78273c2d9e17570b278793c1866777d37bec2f241812537cbbbec331c2d8e1ec70bc38291c128e0997070b8595cc4f9537d8b4487ecc84fa09530f2992ef42f0e0997393e8211c17ce567d17c08385c122e0a470b2385b1c14ae09e705e485fcc14da0bdd040e559f699724625052b87bd4148e0c1d0f73829b2e4fb0a17062b989f65f024cb8a13ec5a24a53a099706cb85e1c108e0cc70b738379c182e389724de92ef4162e0bc90536830745f0208dd06ee87fcc77b20d3d046788bbc3d321e750f918340a977b08bd0b738379c182e0a6d168983072bb7b09db04c65b6f62dd609eb0b2582d2c2f7609070f7d8eb42b37b084711dd5a6f62d320940a4dec5a24e23a1fb2a8dec7c9c114e178704238331c2e8e42b4a75ec36441a5176bd90e082d1aad7b254910f8859742cee174f04278353c139e0acf0b6785d5c1a7a64bd06098284c2d1658b53e5a592f615f616fb0f7d827ec2c96094b05a585d2c14960bab042d8241c2cd609eb06ad834e41272633d066e8233cd67b0cf50fd69d434d61a7174b19ec2dcc1c2a7128be9ec7cf42dd670a9069c87bf4d27a08730f4585a2cfc125128b49ed9ca416e5493d858e87e3ae27b08010f9e998f416d217690497826bc3c72763db64e91f72ac7b1f831ed8598f6f53a4a3d0b5295a74a47a4e5ca51ed00f4113a5c3ca91ec29cc3ce6094f0fd29b772b87b569d381e9a0f4f07a6fdd049f980f4139d783d8597980f4109d683d8bb2980f41a9d703d841f82b3cc07b1fa5272e500f62fee0c8f218c93972dfbb7edd04ef87afc9cba1fa50ba751f762dd609eb0b2582d2c13761efb0b9e82cf49df20a12beeec791c65224ab8b6eec7cf442ae165b04ad8356c2c960b4b0ba585eecbde209eb04fd902a418f941dd8b318304afdbb569d356e8253c3f4a21570b2d8256c2c960b4b0525995b2d5bb1689272e87e94174a09a50b6785d5c2c9e1e4f2d2e8254c18661693354c8297418ba085d37ce87d3c167a08dd14748592c16760afb06098284cb1d21f23058387c1c169608cb069d831ac18da0d490b9482b7410da08cf067a8d5742f0e09c70fb39c574179216c724e48c7eae2bb0b1504b48294416520bcd0b38826d415d94e5d92a485cf4167a49e93c329027451d15a5db54c8297418ba6f9d059e8237451d2164b057d8304cb1d2168b0f839e194119609a506358793c1a920c33056e94a74119e0997067a8b572df3b08010f9e85aec3d7609bb06dd8952474e2164b04a582d2c2e960ba504d2990a411d6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21f106a485eacadc617ab27388252c1516098b0b4d82892a89708010f9e85aec1376164b05a582eac153608db051d85eec3d560a8906449fa2c19ae0d77069787cbc1b5e1faf053782204177a74730bec9c62c2d5e758b0b3291834d315758b86b896904cb170a2f353189ac4fcb22be0b4c5d6904145d498b84a885ac2e3171f7530f49862e19521f290b965fa2e3e7a334137d99eb4c2fc60ab326e982bf43ea60c7cad45c5a243f666b0b0f72827942c6e1ff706978377c17be163f059f90f4cdf661f6f20f982d9413760b4b0f55832243de259f30f2f830cc114a0ba70bd385e1c108e0c270fc38285cc3c96b0b840087cf493e617d92505834d42e6a1f35069b8283c2d7e0dbf0fdf85af41b7a5a0b0b5d826ec2c960b4b0615828ec3d560b7b06448370c182616852279834b4ace608bead05d7ecc6db208bea505c7cf4c3e60cd706bb87cbc1b5e1faf053787af4177a680d2c05907ccbf6616aeac05c5a242d7609bb0b2582d2c17560a9b0f5582dec19120dc30f788304c2fc61e850be78f12c6ec627af13588309c78a62be10bc3832bc2d5e0ba724e99364c111617c91a109fe62b3e70df105f899f4a93e774732c79823bcc3e751d337d9507ce2e7a0b3d056e833745472164b055583224aaf217ab0435831ac89a6094b0ba58232c1456163b05ed87c1ce5a54cf38f9e8328c93a63a43063e513ce100209213749563ce10021f3d04c290f4c1a6a17350f9a834dc141e16bf06df87efc19025673045f8db642d7609bb3ab98592c169608ab051d87aac1a5a0c890f9487fc2eae716bb04dd82eec2c960b4b0465830ac147609070f5582d6c1a5a0e2d26fc832243daa0a953749559ce3f5a5a72b339c59741ae208ecbd39c36543da95a738600833d4113a5e95234194a0c14ce09690bc3989a495a61eb0ba39c20043e7a0b690bb48373c130a0a38b439c5bac13d60deb0b2582d2c2e960bab244957ece16ca712cb7d9c3004117a43d321d9833a415d20bcf0f5782d941c46089d2f4a88e3c3e7143b3acd9858dc3fee0bdf0b1f82cfc3ede65b38fef82d941c4677d2acd9c30042d1208bd2959832d4156a0b370707826fc19de0cbf0711822743f5a088d3a86934b4169209691e8f934e2a5670c010b449c0cca1660871053897e342e1e089d067a97a5414ce178726968379c6f220b3ca859d2ccc2fde0def0f6b85bbc3f5a0cf5044e91a0ca50609691e60934b47a3e0aeea599c388c9a657333860b8385c2f0e0a473e99c2d1c2d8e6d3393588af829a670c010b44918cc82661fe1040882edc196e1fad044e944ce19ea46830658504ce117a1fb326198348c164608ff0fd68227489694633845e87ecc3e260893057f82d94113a0db31a8997a52f8675a13365695b34ac254c3385b292ab4e25a179f2219d34b451b21f710b2582aac1511703384db82a3c3dfe17ff0fbf827bca01a67253be9c2274d5e957d39e25832c2cfa708010b5d826ec2c960b4b052582eac3d562bb105c050f4eb5a661d33f1c5774e100e716128495374e2d7609bb0b2582d2c120e0c0705b98202c624549d3952385a8cb93951d3a6968db62c3a709852d69895242f76087b0b2582d2c15561fab2abc51b4e1b0a66e2bd69ccd0419655ad384c28a944db454ad38bc88f9bae5a70801066e8a91c16e61e8d0705834b4102609210b428361415a144d3840087cf4175617ab06358592c129608cb055585aec19b61f07064485cf43e421f750bba8220c19ba3c150bf152d4e10025a5305d585eac3f56164b04a582d2c15560adb0b5d8336c1a960a8906449da4c2e7a6e533bbc83434121a09c10f9082e02dca708010f9e82204177a36d9047a835b414195a53840087cf489267693274982204177a685326299d14ad8a7098532895314eafd22bc8ba29c3524c2da0ca90b2583224f7d21eaab429c2cf4ab1216bb04dd87bc42c960b4b061582a6c11b609db051d87aac1512799305a18270c1b9e680d06b8969049b260a2f05d385e1cbf454d93ad20828bc18661f95046c82a92f3270d0d04868304c2fc6168506c2823d4dd260b2d0bc687a32dd271f29056853a4ef5265492bb49c20043e7a0b350b9a82832f5271f3d3bbc83434182617e30f4285bf49a5a173d2abc859341c1678290b555524e9a5a0b3cb249da3e41a9144938b6d87b6c1696174b2449c26ec13567e12a849c301c1c0e0b4b0465826ec1b567e12a789c7dc41111771384ae87f243e996713af4a87eb4bbc6750cad89c5b1c6ec60a47070b8ab02a6271f6b044d9f78a862777c92a895f44e184e0c47070b8ab04473d751385c283092aa2709ad3289c270cdb454513857d87bec13f6164b05a585d2c17561eab06dd9f84eaaf20b3caf09c30e42cc2099106bc5d84e1c2208b0ab09d0b3412ca16b920d687ae2b4270b8723668311a942716bb26968592c14963ee8a109c596c12b6164b05a58292c17561eab1f748d96288270bab0fd58592c16960aab06a58fba415116013840d8306c2c96094b052582eac2d5673e2abf1c2bec3df6164b05a58292c17561eab39f1cfba4a3d153e38ff182bec95c61efabef1da1c411895de386188ee2adbc70b47147185e1c182e336eb2f1c2d04172145e3840087cf42d0209e106f0831f48b520930b0f1c7cf4157e354117c8831f2ddc7087304c59db3451d156e384a59b952cdc777f9285651b8e3cba095d3ec485b741a914ae38b2582d2c149662e39f74995b285c717f30f2987b12b9c76a6332715b38e180208bd042b8a8b414ad64e385fa8253c14d226b111fd8309c1c4e178705238215c10ce53630f428207c3f2a08d912d09fe64126a17d3068a8d47a96c70b4b04dd8f47aa6c74aad0b4f85e9442ae5d638b2d8796c12b6164b04a582d2c1496089b06e587aac10020b1d0fb89be8c1a8a088911d487d0492a94e638fd99e0943ca617f3062a824d4198a1f24b531c3004117a0cc70b6385e1c148e0c2706238385cfdc94c63845e87ae42d722e09064c87b6474415863861385e1c164e0ca705dc85c12c0c7) (ReplayFast.packedGroup 6 0x1eb10ba38211c11ce1ecd0b6687c8c10ba3cc3050950dee1002093132f1834c2daf709cf3761535ee12de091f068f90b34bf65457b86098c4e49809597b862e9c5ec2e79497bbe3487cf2e2f71f3d0b5d836ec2c96174b0bdd8241c13f60a133e348304accf716bb06dd8592c2e9617bb0483827ec6271527b8fa38fe042e19427bab668be02f8f71f3d069c97ca463e14c7b8fd59d1eebb122a50aa3dc5e1c2c8e1797354e5e1ee1a96087b3bdd5a1ee142a4758a43dc28543d462dc31d87581ee13f63d911b915feee10c60accafddceba454a16fbb852585eecef772a513cdd55eee180216890438829c4113a36d92f9a85c3ae7771f1d19a085d0c19860b3d043d9f62416961fab251d556ee3f660df33181516ee9f361ef8bcddcfba4db4559bb8b9796892d3770c010b448204414220cb70fd6833d4113a2748b75dc5ebc137e7032bb5dd8c0c3f6556bb841085b42cd771e550bf283054133e0d49147485ca42ea20ca9056e85b742c9608bf05b9824ac15560afb0403833d41a0e093104448252c1c2216790fdc822442ce20e1b040985cfc16da1ff9063182eb411661f990ba9974ec19320a75055c88e3c3e195d3b8b44822f4472e178704e38ae4417920ac70b638211c148e1f17070b8350c16f9413b86468ab6c14cd5e3b8b5d826ec1b76164b05a585d2c14961eab059588ea4c5554a3b8b6e952aae47746d311d48292c1a96164b05a58596c2d761fab058385cf4167a703b05b985b749b5a0d48b81dc3574b351503b840087cf41b020b690bb487da411d20cd705378340411021ebd05de8388ca6b675db0b528599412ca0a2f0417969043fca79c0baedc7ecca5b61ff334cd85f3c6ec628e313d789ac4184e0e270bc38291c10ae08670bf989684b8521655146e8ee2c3e620935066c823e46b8152db85b98222ca2b60a31346d8370c11c2544b064587a2c12c60a2532c585abad1b750db0f429056c2f9d50dba0ad85f3c96b65c9b040987fd413460caf0f46838b42d5e56cd36569684c473d4b5b86459e56ae6b70d95040254d6ed4b60b7304459a034a2b6415b0be787a1477020c1324cd9e56e3d160a250f6a828bc2fca4b6aa8adc5e941b4a6b6aa0add91c44d6227af06138389cff321787052385f5410ae0867374d5a96e10e6699b0be79d66cd01a0cd327cd9616c19aa17a5050993664105e1f233031832bab0b76b9b0509936643e46080b0485832bc168a16512031820ba9f371f27045385e1c108e0b87060b8289cbde96b9b86aa82894145e1f95046c830ccc6d6351f0bc38309c4f5d759b86329fa6c1565659bb23889ac28b375c9b06098361411c1699b8f429a5629337087306458304c2fc61e8506d15fa6e13260b72af4dc86843e716e9b8b4487ecc17560a9b048382dcc111617f3044a824d414aa1f9505e4828bc2f925a40ae4dd62ac2d4a0cd504aa87e9418ca17a506d29abac2e7a0b3d042e82374fe360b432d755fc6e117a1fb3398d879f412fa0df305f982edc3d1e1faf06df8f47cbeb1731ba48d87dbc179e17ef0677827bc1ade089d1b6c8f47c2dde0aef067a82eb4fca9691b9348921e292377e1b0b9785ebc3cde089d2d125f86e18021689220d829042c821fe105088272418ee1fd70619822748b3236d91e8f8204c196e1f370f91833d4175a355d1bd4827328837168935f5837243fee0bdf059f8797c1866089d1b6c8f47c3fbe17df067a82eb4bcaa355ca3f5cf974e2aa49b929fc5afae8bd663eb04df831fca35563eba6f585b7c14be7e6536f5c227491694debaaf58db64e06555eba37582274e2a945eb860085a243c820871063885b242f1e61eb84fb85bdcfdd708bd044e830cccd86324b19a594864194946eba55694fe2f5d71e893dd656bae8b320c12b575c7cf42d7609bb06dd8592c1696174b05d58276c147617bb0f4385b6c16f609fb06098204c1686177d3fb5836f4ed260dc2bfb5d25ac1ad20cd706bb834bc3e5e0daf0fd7829bc1b9e6b6b851792dae105e1f95046c98dae3f664c6335318309c1c4e26b10bc38291c174e0857043389684f15a4e62a4b5c30043e7a08bd3bbc831f4160608832655931acb0d60ce9056b82ddc2e5e17af05e787abc3d72526b86138389c2f0e0a47066387d1cda654c6b845e87ecc1a46172306f78ec1419bd586b860085a24bd5667ab0438829c42e1e09f7044e830cc19ea5e951d4f83072cf5775ab0fb785fbc19de09ef06b782dbc2dde089d061997a548c4a09671ed694a72eb57463324d582f7c3cbe1fdf374a82274bd2949abb0d5826fca357089d2c0a586aee06641abafd992ab42f3d5eab860085a242c821fe1040887b2413920c77065b87f5c3f5a089d1da9832c2c55708013b7c9a7e416627af906a4532aec9560add2a55deeb41a9164ab87169f36444061e8cac55d144c96a65dd334399f4ac1ad2172f045785ebc10de1e6f21e99becc179e41f304dd82d2c3d560c892cf98227416ca0e232d125f4aeeb960b43060985f8c2d0a098506c283554d2560e233a395a4aec456512b20f99becaa2570d35069b8283c1bbe16bf06df87efc11de42cd156085cfc182e0e17152385e1c148e7d33045f588ae10021f3d0b5d826ec2c960b4b06158276c147617bb0f4387aac191244f335e5834d42e6a1f35069b8283c1bbe16bf06df87efc11de0d2d15609cccc117d6bcb84009becc99e61e8d069682cb43e420add33e95b72e2d7662f917ef5d72e10021f3d051896a2cc2960d35059a85cd43e6a087d069b8283c1bbe16bf06df87efc16020c8131a5823bcf19636d90b5d826ec2c960b4b0615828ec3d560e2d06968322415ba6e93284a85a14eae578cb845f9d52cd19716bb0f5d826ec2c96094b05a587f2c3fb61eab0544832243ee20d7104cf89004fa96096506f885cfca55a095eb1a5c26143d860c12bea5c3174169a0d4d04d187a42ea97173d059e9692c15120c892abc832a49ce20a8b05b6822cac29708010f9e9512c167a41f337d985da411d20881352583224b4972ed905555a92e1952)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb95048487b541b1609a92ed182b8c1ac60e3106dc835e2d6af085d062e829742e7e50973d9696e5c2d761ebb04dd82eec2c96094b05a58232c1156096b04758346c15360907147487f2c2f361eab05ad82dcc172a1ed5252b90dec122a1f2927895295e2f725d1705c295e5c2eb274570fca8257c11a62d1eba2bdc15c126209510f948309412be23fb046c9618ae0af0e310b3c826a410260df106318257c47f608d93ed155e5e2ea20d630498859e410255b9799f48a364167a164b046e85b742d521ea9065485f2c1556165b040382dcc1262437b0f6a822241a0e1f070bf2859e43f720b6d04a58232c133e081304598386c19f60c6b063185d4c2ec61ff9335d87e641c6a0bd50b5c8309c144e1787042396aa4472e0b17053a8326417460d5306815425ede2e28d90b2587b2c11c2616cb78bc5aec1376164b05a5828ec120e0dcb3c8b82384d19608beb98bcf47c67d239c2b18bc7ecc64966ca71efd5745e2fca17a50fb887b5411121e9505ca87fc2f22f22ef05b982b8c19ba0e2cb88bc2eac18d6164b04658596c3e0e2aef270bc7a5416e57617b10b9e85c167a2ce9340b5e85e2d763a710b258241c3d0e6cf505b95885e3d460a5d167b5f05e91d20a13060997f9c3d46096305b98241c2c9616bb340bc5cf4167a165d10a85405e1bd20d44b00bc5cf4167a0a5d171157f9e14261ea3137353f9e829a0c00bbf3c7a8c142a0b78b3f3c5eb467c147e786a587d2cd8d20b4b04659109ae7cf0d4f056798f9e139e16cf3f7389ac4198e16c70bc38291c14ce0c47070b9879ccf8608cf38f3c7eb4a3cf2f812d395879e3e9e086d33015fb9e99ce1f4f36bd821b482063f0912e89739a8dcf56bb04005eb9e18020c17068b85e1c128e0a670f238b8c42e197ce7860a8d022b9cf208120b38233a99cf0b8d38bd99f0c119e1fad347392d9c149d68e7b2b387a248a4d70e78b528799416ca0d650f278313c2c9e6da32eb38293cdaf6750333e18233c3f5a4b67ad39833d4104678a7234187e443d615d67b69387d3c10da410338ac5559e14a23fc2b2b3d9f0c13463b81062e965ec15f616fb38d3834f2c2cf178706335059eef4e4c67057d85bec2c96094b04ed859ac190e1e8d0b5887ac412a20e11220087a8c142a0a5d17378bc8c16154c67850982a8c80cd5467857d85bec2c96094b05f58276c18360db90f469a66c8801406785098304c3d4609630b319f622ef4f75a71b1155e9e182e17870fb38225cff755ba78bc382d1c57c14ba78bc38591c170e0c1704b39980afb4f0c0105c38339c47614da78be8822b2eb4f1f3d0b9e981ec1aba0a1306098911c154626c0b8d3c592c129628e904ed87f6c190e0a1504c68825aed4f0a670f3385e1c148e0b87066387d1cf84d4aa78436859d410a2527b0f5850a9e10020b811fe087d82d94f309b0bd95329e3e7a0c7d3ec4902742f7544a78bc88e082f14f0c01045e9c20cee4e178705c382d9c19ce0c1704a083634ac7a0b7cbb93c5a24168e0a670b5887ac42e1a08310708826d41792752706288268c149d5d278410826a2da4f4e270f2c9f89aea4f0a132bd48ef7415f5452792e88ee0413460d49057d825742d22164b2ede9dea2fc4f6dbd06f490784ac4d4e27b6de837a42c71562784008ee0413460de90bf28d8442df60b4111c85489e163a4826b113da3d4b1ea550cbe13c5a243d62748d1dfe5309e102a0b72ba13c305c1a4e5ef4b213c2e44166144278583829ecb04f0a1324bd8304a904f763d2cbd94d1c7e1225d10b9e82cf411ba2bd93ba393d1cab765b47346385f64b58e0e233ee3923a418260c6334dd5f71edd7675c70b9782f7cd58d75c78600822f49d8e6ac7065a82ad43e7e0cbf0bd69471e3e1a1e673a868291c12d20a511c1053b1e180208bd067482ba43d5e526b065c56b1ebf1a57bab563dbaeca58e0b3f32d954b1e16ca0e2323198a36443e2164b06a48596c3d5244c6b263d7ecc14fd44c7844e906ac8fd632eeb463d521cab0e1f6f0bf782bbc13de1ed70fbb82f3cae8d4f4791d495da2ee8f59cd2ebc55d1e10da5b470b77909ec968d5b47856e9481c1a914b47b903969cc2ddd5347aadd9951caa8e54870f6b825bc3eee0bcf32435551e2fb25e46b2a3c3004117a0cb5055a85ad4166e0e0f05ef826fc3e7e4387070f5791e9c8e0dd728235391e180208bd2623833a415d216e905578388c16ca1651055c8816c1c4e0835052387d1c4fc14c47a7c385e3c1a1e5f8d05b28594410da72070b879c11e78965ab8a823c5c7c183e0c9f067b87f3ce40e4d7aa7c3c3004117a6587065a82ad42d6a0b370f9782f7c137e1f3f0ba790e1e2ca2086d2ac38388c3e1a631533bd5561ea90e0ceeb2c3c30042d1264870ff08204414220cd705db831dc3e6e175727439521c3dad4e878bec82d94117a6f8d0436832c4168e1f471b3185e1c148e0ce7071385ae42c86094306569c81c196d54879ccc9e6eac90f16890fd99c01cd80e48e91ad48284c3e4655bb39039981c2fb20b65258385b941bca0b3f0fa4991c444460e2322dd52c1ee20e0e2305b29641c860f08bd0fd987c4c11260b7f057f8f90c79826cad1da08e9f2b20f28e31bb19b4cc704571078bff879fc3efe500d339282eb4dbc637630b288e88c19616607b4039e6ec2dde17ef0577827bcf00d7207b33d8cfa2a40f1e890be497334f5d57c078b5d9c584bc756c0786a782b3c139e16cf0fa782274ea0578078bd69601e113a5502b403c353cf3761f6eb803c20043e7a0b690bb4834bc1b5e1faf053787af4177a1f8f06579dd341b9e680d29fd953eae7f71e8926d654fee2d761ebb04dd836ec177664290b258252c1696174b0465821cc17560a9b04ed828ec127608fb0ffd8241c1836089b0fbd8372c16f60c0704fd82d6ca0760a1306098202cf9f6659b367d85d8af9f70add06369924ad9f70b630b579b78c798154fb8b9e923a414ba0a1306099c6a410e6168b321482cf2c1f70801041087b42fef71f27045385e1c108e0c1705138b702cef7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72ef871182232a5df09dd05e985fb285df0aab0f558592c169617bb048387becb04d64ef8bab829dc2cee084f0ba79cf9a91df1f3d3eb785cf4167a43c925b78592c15f6080705098304c19660ab3040582a0c15fa689ca5b7c5eec120e0b7306058d544f7317d6f8b5d836ecab2a164b0ba585eec120e09fb298a5e5be19ca0df72e7185dba92df17cd1a0f5c5be2e7a46e3059e585beacde2dd0a0b7c7a14130a096eaf37c29742cba0b7305ca83522acdf0bab0fd5831ac2c960b4b046582bec10f61f073507589be168e3cc0a137c30042d124d4d1560829fc182e0e17068b85e1c148e094705a385b1c3c8e16b10f5885f4410622fa0afd7d83dc3e796faf85b9831f41ac60aa30ff159ebe2dd6165b057d9c83c2c716baf844e98f9a975f0de9343b8abbc1b721e9534cd82dcabb5f56cd28f35b6be1aca1e65215785b3c2c9e1e4f0ba78273c835e1f4f3b57821b4be5d61af85a083642835f1ead27579c39c1c3a597aa757d1f9c862576af85c6821b4f55e27e105275eabe1bd2687710408233c2d5a4c6724c59519a855f5227055685ab43d5a47b734e79bcbc197e0a7f057f97cbc4fc20bb9059385c9c2f0e0a47044e9c40abe5f089d20815bcbece5e0d5f0b6f9acbc16bd672fbe978297c1b3e0b9f3597d4cbc1772452f36bc54cbe164e178705a388202fa5f71cf3a9782ee4b74e0b26ba97c5ee4945e1e893497514be168e1787060b9c79ad25f0df93d178fba414961e4b06a58592c12960b4b0b2d828ac1ad60b07307d92f3af45f0b1d3abb9680cbe1d4a2f86a4825c43fca502f21e787fa410322311049c88f842dd61eeb0f4a8592c12962a390fe5859ac9d79502f9f748598414960d4b0b2582d2c2f960a6b0b2d82c1c1b220d290f6a835749c2d4bcf8b4a9023c3daa16dd261350f3e1a721eeb04f5837ac12960b4b0ba58226c12b609ab205283512d39f4b4f23675273e1bd60d38b8e7c2eac3f56164b05a585bac1a962e871f749680aed9f1705064287d8c17b146cf8600822f4859e0cb5055a832fcea1a089d0b8650b3e113a58cf053f82bfc82061eb10b58821443fa20bd12a415633eb74e082706f397d3ca5060af50b7a82f64b5ed5f4f8600822f43f6608930649859f4b5ee0bd904d087a8418394b4f8b4482d242f92089d22c79ac3c8a9e0d5f0b6f85d7c16be410310405153ebf1e1eb105a387d1c2f0e0a4705c38305c3cce564f33278387c123e0c9f33015593e1b3e404eb327c20042fca0de9343b9513ce61e54770b7587bace71e164b04a5830ac3f9624210f685513e7dd2166105258352c2c960b4b0be58206c2fd609911d285013e14be660305cf57e3e18020a510bc882dfc14fe1f3f06188af84cd060b470b7a89662e71f16eb06f58592c2e960bab04b5826ac1a92408f06f8830f41911458f84f491a3ca31e55670b58830c414fd518f845e85d1c3e8e0847052387f1c3cce099904118240c1519468f862882c74180208bd0f5882d1c2e8e1f470bc38211c148e0c170fe38229c3cce3991060182e6410820bc105468be0414be5f0f0b6f5023e2d2a0df104d457c3eeaee1f7117439104c14960d490b25837c474055b0f9c818292ad61f0c51199087ac2e61f0939069c837a4eff9430f8600822f419d20ae90b7487ba412ee0b2f045782ebc10de166f0f379703ae21f0801049c834e419120aab0b258292c12d6090705b982e543daa09a913779f1c2d41f1ead383b8920ae41f1ed5050a925dac41f0b1d2bf19d5dcf5ed5c0fa407828d41baa084f05349489c2d5a1ead0f579f1dc155d480fb3fb87ea417aa26b1042782b1ca44e08470b5682a9c84ee1eaeb3fbd89dc109e0a69291382ab42d5a1ead0f5782abc8dee0c9504ea96bdc2d121fb305a485f2414a242130f6a99bdc3f9e17e506179dbf42caa0b470ba385e1c108e085706d390b8acdef332136bc51bde9eee5af6bd7bddddcd5ed5af7add39b9dad5ef08013e7b8fba45d0e093905f4989c2f9ef1f3d05258352c3e96164b05a58232c2cb608870583829ec3daa0d9505b9983de14ba1ea30ff182c2c3cc624c6a7bbc2944c2ed77778f9e8285492ee16391743829641a961f4b05a58232c160e0a7b05b9831f41ac60aa329f15d5de2dd60deb0b2585d2c14960bab04d59cf8a92ef17e9063c8df443fc561778f58999dc168d7e77849c91b9c3ff16e778b448331c5b417677868d82a6cea2566778bc38329c84ed7a778400824e4e0e20c253be483084854d62778fd28213a84ef0c310b825f1de18621705065385e1c168e67e6aa3bc37a42fca0d390b758f9443dd56877854a821647ea17077a4bd8284aa0ef2a510fd290f4c14f65fb798888fba2df6f457b059e53ede135a1761362955ede10b20a9511f051ede117a1fb30f3e825f412460d230591836dc176e1e8f0fd7828fc40e276babadbc256c13761ed50685824f2f36f0b4f053482274a16e77d7201b9575cbd5a6fd7059e8cfa47a3e21f1046e9275c117e173f06a4833d4175a1fab27388323482760b4b377182a2c13160a670f7882c6c2fca178705c28d5741c4a0c3304af542de2e521e893beb923a479b2403737eb940dce06e5137146c85cf4167a36d91e8f8592c10ba1ea90654822fc2e7e0aab0b2d87b5411125e9538ba82f942ce2166704b482944aab151378b5d87aec13760bbb0b258252c169608cb068d87f2c11361fdb0f5582d6cfa96173f04369040caa060a1f3a1b8267c1aca7836ba1bc7dc42fca5017190482222f06f16893bbe82f244d625566b81bc3584f6595037847797f5c1b85403784bd91fa416f55fd7a5eb9db5adfaf1fa506328370aefaf098506c28378cb93608e10f6591fa41b954bd784b285994133e095f0fb882e4c1be20aed0444974442e7555d78b5d87aec2c96094b120085ceccce549d799f48a3642e7a3d1f10f88592c1a923b130b45939c2edaf1e8935ab85cf42d761ebb05dd8592c129608cb04b582fac120e1e870fb58306c2f36173b05ad87db411da0993071982e4ca12e28e905b982464f65a) (ReplayFast.packedGroup 6 0x9981a25f8decc46f5a9818f4a9042393030a695e408b6441279b181c8c0858e3a30322c304006460610021f3d0fec828843cb21f61063e85d04d53d9e81bd3b858e4e0e216450522a0a047e45b6818fd982d1c2e8e178704238215c1b8e17f305ae8ae43b50308010694986bc1511aa8186468ce04d2fd8a81a83b9209be50320813d2c82f54b37a0ac6f140c59d44501a2818bf482a8c1af18281bc3f87cf3f9030a6904446f2061a9662e2ee40c29643cc63e9133d76b206186276cee640c7e5447f608d906138e48c2e499481858c834542d8a27170f5c61206117a17190f28832e413f20ad93d546a2062d12285b2e4162207ee02af00f840dbbbca3a660170b5d826ec2c960b4b05d5825ac3d56e30106f898dd41a91af019523826ecb3e63248fb80c2004548e16bb0f5d826ec2c96094b05a58292c1756096b0b3587aadc6020df10484830841a927e7f064896bbbc6030801044485d0412e20b8106a482084f5dd9d018b5d87aec1376164b04a582d2c1756096b049d85cec1b961eab062e9474c18da637506a482b74a3feb1010476821d4fcfdb1018400830841042088904d4987a3820371ef2f7797fbc2e7e08bf1523981ec3d7609bb04a582d2c3f961fdb06e587aac11c2459b054487b8cee265888ed00c2eac15365a40f500c2d5c14d21f1d06329277c9bfe72ff0ba18330c668245e3043d8238416967edf05839805c3ee22903045b9f0cc17adb401a4e994be3a80316bb0f5d826ec1776164b04a582d2c11960bab054d8276c14761ffb04838a3a41836089b0fbd8372c13d60b7b060382d6ca0755fff840087cf41a6a0b350b9a87cd4116a0dbf0fdf82c04190253feb9ffc358ce6b553ff85a19e6dac7ff1f1b044d8592c12961ebb146c537fe2d7609bb06dd8592c1696174b0bdd8241c180e09fb27bf547fe1002177104849749c11c15effbd7582eac120e1e87147483524c1be0b72bd7fc277cb93d5aff8b578258c93a679a0b97fc7b2c1b960bcb0b2582d2c2e9617bb048387bec140e4f7eb27fccfa4e3be0a15310b563fe17ea587f055685ab43d5a6d7eb07fc20041ac62a2339ad834842da14f7f8f9e9eb4c66820ab329bf82dcc3ea60c8b063e82bf43fc5537f8f9e87a4c10160c7d054187f8adaff597f15608385c148e16c73cbf515fe3e827e7ebcbfc9ac484dd597f844e9157ad2ff08bd057a85bd416fa667f1b488305afcff080105c08292c2c961ecb055592882ccff0c01045e859d414ea2620b53fc2aac3d56164b05a58241c12b67a7305b9571fe3cce750d0523825a43e8e5566b23fccc443d65447f8fa393f9af0ff0bfd063a561fe1c46439f2cef82e34b17e0e1d37df82c7492de733eb7dfc268c194616a32f5f828cc5ef60b03058e8293cd1ea3e5d32df8223413ea2121367187ae44b4209271ed698c5acb7f51bf0f5c97bd42e321f19060b9859c12e951bf845e8309c124e4cbf1efd57afe117a717b3a5f97a0cc97e52270527833d4d1ea0c5d0446834f4994e0b0313d78b84c184e0927265fc280ca8f574bf8be68da5cc97f0b1d053b512fe6f663f72bc5fc7974d0f558bfacbd98f7c827e533f062e85cf42d76164b0bdd8241c3d0e334105b982274b67d473f8f9e85df4c27d5b3fb99f9b3d4e2aa1e4eb99fd7ecc119d533f8f9e821cc3cba16a31f6185cf4ef8a496f0b5d87aec2c96094b04ed85eec3fb6098d063e984fe11fa0d4ca09fd23a418ba3d1f1ccc85aec3d767c070b258252c1756096b04ed824ec2f7609070f4387f2c3fb6173b0643990fc2ee208751bf0590fe10021f3d05c099f7c16e64a3b3d7583524172a09f1306f826a418fa08d10bbe823f4b63d67df8f9e85a8cef8a0c7d290f823f41c2a0a15392058f7e10020db105d8829dc113a0c5d2e50836942f4a1ef723d182bdab3bf56df2faf8243a93bf0c6524775c77e2d7664df0b258337475857edf863287c74151248ef1f3b82aaaadbf40df336fd489cf9bd46df852789ebc184e09270bc38591c10ae179712d098c5af9bf089d32775737e7d7a2121053a87ae4471e0a8cb26fc7cf42d7622ef0b2582b8c2efa09db0f468d2d2c1bf0b953e6c5037eb6be1f4f2fafc22747cba68f504369040c670231fb3dafc9ac49fcd5b5fa2cc82c7479b2399927cf9757cf5d6089d32af5757e66822c5d2c2c829747e3273bab2afd257c8abf0c013263821b47cba6226a4afc5a24ddde33e90b5d87aec2c96094b05d582fac1a3609db051d85eec3d0e166b060d8226c1a921e8d0b9482b74ba720db9282f947bc4d620bc9242f8247c51c63b8b0f8a9cc7a90bf086d20819559aa0bf61d9331c5817e2cb60b5b0b258232c177628d8a7cfdcfecf80e23a91b6c82cf4b9366ae934fc5ae7e14ce0d670bc38251c170e7426a1cfc7ea410d20c69053482d5411aa4a9f053b83524175617ab06358592c129608cb057d8261c3e0e54d93b4f9c4b4119d769fa5d082b8c2d46240305b983374f9b16a9f862982312953f0a7706a4985bc4ba21f4f2f778293ab93f17650fb28239419ca0a3706fb824bc165e1edf051f824fc16ca0e2305fa92ab4f2de169f0b2f9fe8c129e0a692eb187b528e3f0937060783522b63f098d06a65ac7e2c9616bb1b6c5cc7e1802168905e887f441792751f0b8c8dc84dc3d751fbfbd99bf41a0a09050f9c8389cff320a4704258219cb851611f8b2896ae2823f1e5d0b518a5742e796e1f860089ebc66de17c306118345cbd360947066c992e2943f0afb3a0f923a2a43f0a5d1e5c5887e3e7a440112238592c18fa0afb20ee5d07ee2c22dd0aa0fc29a42ced641f8400836c417620889053b5a07e184e0a270bc38211cdcee08a70f8a99bf2bfdf2be13f2c8940414461fc30b9c886828fdf0c010b4487f8410220c1105db8375c3e620b470ba385e1c108e0ca7060b8229c55823c4b06ea87f542e0a0b39067c5c7beb62626b0a8f7c331c2d8e178705239f44abddf42cd1e295bbbe120e1f070b258232c2d760c6b340b5ebbe15ba09a8ad77c25741a516aef8b5d87eace2dd)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e870b9d82dcccce66ee312008362da8c21ed30f9482165ae420de93b3b61f862fca0a15060a8267d18c20d49120085eac18d6164b04a58232c15f60a2b070d87c1c16e60d63307f821e43fc59de1b10787e241002620f06d882ec43e02a5a0eaf0c2f8c13c608c30b61a87850bc31f4f046797cbcf4b20cc70bc38299c113aaa80c4f0c7ecc198e1ec70bc38251c132ee0e0d0f0c29a43f4acee14f707fb86163abee1853d97edc91f19ee18f9e85cfc121e8460e770c20043e7a1fb34030b1184166a08b5058083204117e0b1d48b0a55843daa0c95054a826541b2a095f2aebb7d842f92165d06b8999cc127a0b3b0b9d87cec11ba164b04a582d2c17560a1b048385aac3cd60a8705b982a25f902687b0ff9820e43de21693407085e1c168e0997607087b1c128ee0e18b2b89684c8fdc0e19358ae28301c30cc713588e6c48449df618fd9890041a92164b0fd5831ac2f960aab040d87c6c110e0b4b04658264416361f070bbc9d0dc16e609e9061c8267c3fe60a5d058582a242d2616715ab085e1c198e08573d2c896842fe61f470be98291c172e1eb2dab0c269cdf8a626ecab0c596c3cb6164b04a587f2c1836173b333989004132217290bbc822741bd241033c1b8267b22c31e550bf282854182a099f463083524480217ab06358592c129608cb055582cec17f60a2b070d8261c3e0e0a530b6882dcc3eda0aed07028222c107a16710fcc820e410b20d8b06448257c2ea61ef1794082d1c2f0e0cc7261289ac414a2b680c630c5ca4be5e089d3c1b7518612d61ffb0f439023c7dcdc4618f9ea118618fa17bb043d829ec2c960b4b046582aac2cb61fab0fa58fba540c20c151b2c681863daa09957fd060186c97e6b58ffd0cfba493f20d48efd0c20043e7a0b690bb487da41102eda10fc787e94ee9a747305f18278d9742164b06158286c100a0c0504ca85b43974317cb040d825e4182a5e12e9d0cbe04182e0e17068b85e1c148e094705a385b1c3c8ef8a0f6d0c5bac3dd6164b04a58286c120e0c1b34ac9cffc16e5a5a1858ebf204155616ab0f558592c12960b4b061585eec120e0c8704ad87bec2da281a10f2a97ebcd4fd81a18f9e87b55b9020a1537d767a86100209b9755087b54132a0d9506a482dcc12e20d5d6d40834a413560d910ba585984158249cef550c20543fca0b7306a48a88c2dba1f293abb87dc4e21efc812d878fba3f943169525176f2862fca4baf565087b53d943cf2104d46b286bcde093d04c587aa42f29b4a1abdb82a5410b2d0a13adb87fe42d527e76fc50c9ac54141b8a18b4487954bcde099506a485f241ae20bc95b90834a3a1430b73048a87a24c1fda0a1a7f38af8414fd80a1850a8305416e60d490b6e837c4811ecf21b07d9c43b1e43173f2b66822fb6e4308313b0975c86152a08590f6a9dd3471a2095ac390c7b2c2dd61f1b58c09e80b36430b55046a858f45ba20bab0bd587eac2c96094b05a587b2c2dd61f1b0bad82cec2d360d4b069d821ecf40691814f407d486153a169d055b87c3c135e0abf04ff87bbc130af1210667829a5d2430b1d5490f2604127a2f9115287c4863f4a0cced890c5f6416ca0e234c2097d7d85820aad5ae0822757782cdc10534bb084153a1e9d055b87c3c135e0abf76208d5042d761ebb04dd8592c12960b4b052585cec1b961eab058e820047cba49b90fcf87dc5f90208ed054483084118223a904707b0861002d82104f0837842fc216490b9b82c74823e3d1f0b5d8592c88021fad045b76086b93e0b1d040087cf47cba49b967e0961fc16d208e90f3b832bc105e459931ff9ebac7a3e1f710bd28c65da801cfc1840087cf4166a08b50b9f8267c18ba3d1f0fb887aec6d3e08ecdde0c7cf42f7a1fbd04898344c1626171304b9835cc2f6e098f055e826f418e6167306bf87b3c14d246ad06e192d8c16f5cdc185ab8333c129ea440dae0c7a141b0a16d506aa833543f5ad9c14ce0aab04163dd9c1d5608227b3383eac144e0bc70555820d1ec4e0eab0413adf1c1e8e0aab042f9dd1c1f0e0822748dbde1c1e0e0aab04123dc1c1844eb7b04101e0b1d7ea077b07dd8208f75cc07bb06dbc66b9f1f2e996fc111a1ef504fa8820c4242241b0f5c837b413da0bed061385e1c58d9eac1840faab064f5e0c27049385e1c2c8e08570bcb89684113a6316e160fb304106e7aff0f42947bdb282081ef660fd105028291416aa0a8d041462e8c1044eac3042d5e0caf6c60b7d05e2828440ec60c7a14a3de8340f460c2d5d48821e8528f7b6504149db0c1844eabd05e28284414fa0b7d042e7e1737048795b7bbe8309a3297c67d06117e08b72c3f6bd063d0a0d55066a947bc4d62f341058e8f47c13763e5d347a82d2c151a1eab32df9907c143e09d75cc08347be683091f36f187ac42d621fd1111168d062d5a1ead053f60d07b28217cefea0c20043e7a0b350f9a82c04190216bd06de8287cbffec100eaa0c33fc1afe16ad42a082275528185418f42947bc113ed941bf2c89ebc4782d840d4a0d4be41346089f78a0d6c4cdbc63e5d6c206450614d216d505ab87b3d48818141854e85a74133a09af04ff85dfc2cfe16ad044eb590414d20cceeb20c34f42d761ebb06dd8592c1296174b051d87f6c13f68241058f9ae7c151a0c8d04da835d41a9a0e2d06518598cc3c582418f428268c770277c5239f9878bd8830da50bd287d7c8f461f9efa20c22752881b44185a0821d416999441867a9a3d41919a44185a787e3cb1fd8441850f8275c2f9e58feec20c9ac4f84d98418b4487ecc193a0d9d05ce85e743f3a16b70447836bc107e16bf05ff82275df01bf81845e8338caf4e0b7cf7c0c2b3c14d2f7810b569baebef036ebb0be6a7605e7028b817dc08355419aab980fdc0dd2846d2e16a3065185aec5ef6164b2f7f62e061b0a9980f9c0c79fdbb0236d922cc87aece3be094b052e8321c90f66c04eec0c7a14d8099d81a91387a141b0a0d55066a85c7c95ea27af061385e1c170e0c175cc09e4543cfdb9819b6c82c753a01) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ab0f558592c12960b4b05f585eec120e0c1b04ad92ebc54a208f73a818243c3d5a42eec738ec9c411de0d6f05b782275d4e248274f5882d0c12de56730bf29d85c2dddea71855685ab43d5a16ef4b5882bbb64e3ec715f708a944855de2718bdd821ec2c960b4b040d8596c2fd60b0725d77b1c610021f3d059a822d416020c8104cf8257c113ac8710fb895fa59f82fc8104369040c1be255d7398b721c6155a16ad0f56822fd2d62173ec838fd485f56208ef06e785b5c2eee176f05f7822759f620a69062773ec71d6289b15ad887a141b0a0d5520b79d40c15de0c4f040082c74afd235a9062e8f47d73024d2d0b5d87aec2c96094b05d5825ac13b61fcb0fed82635eb620b81588098dd451d2d181208f7d6c768820800dad8f66c4171a0c4f291382c74ea06096f6158993fc2dddd9b185778313ca44e0b43058e904fb13630cd5062796d94a44e7ddd3bbe82d0c163adeb104369040cf6bddeb1a09f82bbb3d63482705a1904fcea060aeec758c5ab43d5a16ef615882bbb2d635c7f2d0995b34cc05c6b184cb92e9c2f2dfab18f9e826155e6217bd0fde835cc2f6e098f415885ab43d5a0cff06bf822758563427b4e1860ac6113aff3106bf98784be3a0b432ed68200418023e5d4e1887b3c19fe0b1d250982cf4d02e0add2209996b43ee21771062f82e04eefa1fc104a089ac410da41033c1b821443fa208b0ff98d8784bb5a1ecf4f98c2c7494263d1ed798ef24595a29dd17698829a4129edb3105ab82d3cdd860a7716e8931ecc2dddb31870e829dc16ae0b4f21bc8293c943e1fab063582d2c1196087b0f838a9446272582704679e01c3e9ded318400aff45a062d13104c0823dc113ac9313a818243b4a630a7706b092fe42d561eab04a582d2c3f960d2b3213724c7e2623d1f053b7c4c62d76a51138bd744c61002f6310b40827842fc209d7044e9d40c2e6e0c5d47189c5ec118633dcc718cf47c16adf631840087cf5b8620b350f9a822d416020c81050f82275d46275030b9f7a8c764620b4f1e8f82c74e06e55d6d918c2d3c163a3d1f0f5d9575c12961e890fe587f6cfa95dc31e928b3f43386308bd0fd982eb419eae09105338259c2f0e16470b738379c182e08570bcb829b44b426a9d297793ff3506316bb044e9d40c3e9e5f434288740c6106e0df70f6f8855c2cb6164b37dd8253b7fa31fa505a782d5c14ee094f67e8e5f441686c290fbe8c30cc19ea76c33d7365f47e7a20a4f044e993bc118616c315289d40c2f76087b0fa78592c16966aeef9e8c3874149e64ef15289d40cace617bb0fa797a0c2c9616bb1b436774610021f3d06c082da42ed208e90fab879dc125e0d01044082ef42f9ec6d14ce887e943f1d99d18fc7a9b4416860b1d044e959ccea0616af065796bfc67d2b4010b5d8592c19ba0bab054d8236c14761ffb0f439ebac3eea0d4930c582e544edda6d1858eac3438da30a690b3482b545ba20bab0b2587b2c2dd63296e568c20043e7aed5106c082da42ed21f69047487d5c3cee092f068087af4177aa4d10634859a411aa2dd105d58592c2f96081b37ac693463f1e1fa5058e98ffd61a20b430518b0d44195e9f5104368592da1a1b0d1bb1e858e3a1a317cb040d85aec43e236d937ac85abc2fcadf11041767d461756093b0ffd8241c3d0e28d90f5d826ec12960b4b0fe58306c3eb6173b0bfd827acd3360c75051c82dcd06a24a3b37acb6804bc261ed30f2a963e386a3df414b8860d46182a165d06b88fc8ca02e0a52f6a8f264590a20a6952a8820dc1bee1edf10ab8e544df75a551844e82005a2a209814ca8992fcc83d9951855587aac2c960b4b0bdd8241c3df62470e8a8c200564a2168104f08378417c217e11d38a56454502ba5105a18be04182e0e170bc38291c168e16c713588af84116e77e7310f6e946163a173d059e82974ace608b7310f833749b91b251f128b4946a44e0b1d283b7894610021f3d059a85cd43e6a08b50580832042d7a0dbd522882d0c5f020b1d22cc9f05c77028f20d228c2c748b3253ff1dc09f05c2e7e08bf05d6971fdc121c85184a782d3c74e2e99152c8a564414eefb91044e82d5c5ba264ef05a18593c11862a510bdd821ec2c960b4b0bed82bec110e17eb06ed82c1d0d21fb918bf2837a5eb222dd1044e993bc54a217bb043d831ec2c960b4b0ba58596c2fd60b070b8d87b54975e1785280b955c4bcde096d0b9e7d646100209e105f0879e32b23081b42c88306b4b231f1b044da16462c96094b0bdd8241c2df62470f4c8c7eace8f625d0e4c8c2b543f4a0ba505a7829dc16ae094f1d389aebc168608c3152885eec10f6164b05a58206c2fb60afb044385fac1bb60b070b27822750d23da9104678d41cb2f1da918be6826349cf20c5d04d18830c1a7a0d4d0409859b42d1678bf05b970a4616ae0a7705a79aebb79230aad0b5687ab41b5ab4910b9b822dc84f65672da48f4e8521221f650472837dc125e1edf04a7829a43f4a0b1d0f6aaa2462cb6095b0b2582d2c2f762a515e4064247de228090f048c2a34191a0a7534bf60246ace6a3412c038347bbe23089d348d97a53de23f9116288a14443f4ad7112b3982c3bae23e7114b88d59cc2d5de711e388959cc14fdc711ab39822fcbd0660132509afb8454a2bc8105a587eac2fd60a5b04ad82c1d7942179f6e8887b54182a8c6106a477446163a4a135e4082d2c3f560a5b055d82c1cbcdeaca154c0b26034a23302115287144614d28511ab398233bf223dfa16af0a6443b2231fa531076644610021f3d42f0829a43f4a9de1059a822d4101e0b010640836f42e7e08bf058ea2044192a1e55054a826541b2a095f2aebbe04416e61ff30f5182974127a08dd490882eac2c9617cb040d82cec15f666730ff1826444b6192118b44835242f920d71333985cec3e76094b05a585aac3cd60a877e409a1ec3de2169344f089ac581c20bc9277682d1bf02309070f838592c11960b3b0635999cc1a918811c3f087b542cb61e5b4ab08592c129616e30f5187fec120e) (ReplayFast.packedGroup 6 0x17a530f56eaa7b1520801209f9817cafd263ff0687821b4f5d6d4a90b7b85f943ee244330f6abf20411520c21664083524fcfe09f70fa09c45c2f8a3196ea54e9ca4fdd6df1104fb85c3cec2e36d9050a9c77bb1530cf74a4085bdc1002a7296640827dc3ee2413f2bf498ffc886699097e40879542f8a0bf122bf83513de530a690b6a82d5c2e9e1f8f04a78333c109ef428f394c36bd5011a729845e87ecc3cfa097d04918348c16460df305f9836dc176e168f0f4787ebc147e0dbf0b7f87ffc40e216896f1487a14130a1f1f06f782d941c4629634c948309c144e0e270bc38211c148e0ca7045387d1dfc519929860085a24706216b9066c8e9f412820b870fc385e1c108e1f270553bf8a7dc522d415440778a7e8520bf557147b8a618a24ac2d714c28cc2d9e522705a191eddcc520b655314798a6163ace48d314c5f657692a549070ebb52411fdda2985a59e1eb34531fb3067a989e4175a0a670b338259c2f0e08470b2385b9c1bce0857047385e5c14da52ef0bf99aa742e161f0b04e67d0a63f520a690b348235415aa0b4f0b4487ecd059217d94be4a37243dca0de505fb8b74417561fab0635ba6442c960b4b04658307c15f6087b0f838a9446272616f124187f7c2fbe0c6306189a70b2f9316890fd9836743f3a088f16e882eac3f560c6b74c88592c169608cb0b8f82bec10f61f0715288c4e4c2de0a130fbf879fc3e4617ad0b28827349f926d78c6e4c273c18021689053b8b74417561fab0635ba6442c960b4b046585bac15f60d4b043d87c1c54a2313930b78920c14260c630f919f1ecef9255bb436487f8410220c11065b8375c57c20b470ba385e1c108e0ca704538a8530d930a332a0f87d3c119e0a4f7d588594418621fd506b287994a37a09f90b278793c13d28720c164c353d999209b7054787bfc2ffeb00904f7733262eae167704e785b3c189e0b6566e0793261a6a0b3706078383c17be98c96c64c29a42e9d98c9d46482c742e9da8c98519b392416ca0bf548649489c2e9d90c98600822f41686bb49065a82ad4137e174f044e8223414ce1e670bc38291c198e1f471358904fc9a721f3f043687f442d61bb49e504822f43f66413f2addac4843e2608930f7982dfc7c86086d36f5b0d26132e0b970bc38291c170e0cc7223f7b5263f5a5e9505338799cea1a17870523825a4894e7da6d2a4c5f35f701c549860085a242c821fe1040882edc18ee6f8d0bab9489c827e1f370436832c4168e1f470bc38291c182e0e270f3385ae4113a5339045e73926cdbeb24945408a944118616c30bdd821ec2c960b4b0b5d87eace2de55bb0b3b85d5c2e9e09cf0567bf02364930bf50f6b85fbc19de0def0fbb827bd3811fc498b1b87fdc17be163f059fbd1243ede8a8106a77d12616ca0bf507118353ca44e089d209f85f7c91d2086d257abfe24191a1fdf19f487aece3be094b052e8321c90f60c1f04fa87bd4b9bdff8985d6b82437f13174f650477e26180208bd067482ba415ae0b770b9785ebc10de1e6f62c482fd4109e522705a1832e4184e0e270bc38291c198e08570fa38219c4d620a3305b289684113a1689209f82abc10da27e12ab385ac43f9e0bc905d4820c4b37609350f5782f94ec2dc58985e7a2a04109df9898600822f43d0a098506c2835543eaa0cd57744833a415d216e9056b82ddc2e5e81898bd782f3c3f9e681f05b287ce3dd130c01045ebf224196a0ab5059b8383c17be09bf067785d3c1c3e0bf50711b0a243e7e089d39778299c3cceb9810bc38291c197e0cc70fa399c4b8513086d244687c33f91316890fd9a7825111216e506f287fdc2c7e0b3f0fb78307c16ca0c0107118884c9f3627af05e88309c2f0e0b8704a085c644f4188898519ac82417eaca0905b2822f43f660e234f848224c2f1e089d1c2567c26180216894284a34243f620871063887a3c19eecc814a408f12c13ee16f74c84a22042e1e2be10fd6838d4e08e0e11044e97a5412ce16470bcb910cc3ee23d1f5c8485ecc3d760ca30b498252ca6258d09845e87ecd62420d23059187c7c52c626b1588461426151e1eff4c206e42618ba3c511e8f664261a1e165104368d6a4e08ef0810b876c426113ac10904bf992d5730208fee084c21b44fc276a70646827d474f99e09860085a243fc2081105db831dc3dae175706eb82fd48fde0a3507118f12c1962086d0fd687cdd73020cb6e504c273c2cee16cf58046c8262fde0def0fbb827bd7811a2098f7f99c95308209eefe04ec02578130bf56e04c28cd381390710b52828d41aca1e657df87d02610021f3d06c0835a416d21769066b879dc1aee0d2f0f97836bc3f5ea8098537924f520120dcf5804c28cda0130bf55890640262fb209854ff882ab42d5a1ead0b57976bc195d9ff18fc793edc3f4ab0d105a187b0df5621e6505179ebacace6da01358f85abbf7e3b5f106678313c2c9e1ecf0f278253c14ee0b4f05ab82615dbe2e3f185189b6bc16862a510bddb89c42c96a83105277b7c6155a16ad0f568233cbb5e1f4edaf8e67c5a3e20a9d0b4e82adc3e1e0abf04ff87bbc130aa920ccf8c20dc1bee1edf0f1f85dbc130aa89110ab747c63e7ab4f10bde8344c2e2617b704c782fbc15be0c5f04c282275d9e25f1d05a19ebad25e20d4906f885a545a3e0a9b0b4d87a6cace6164b04a582d2c19fe0aab30b68792c16d6e300c978c20042f561fab22098252c16960b710b4d8352c4d3decf1855685ab43d5a0cff4b58835fb69e308017fb885a0413c20be10b6b82f5c130a089d787882ab42d5a1ead045ba5ac42e6df0f1f0788275cea0680f10b9b783c62fca0de94ac8879e301e3f1311e8f7fdc776e2098506c2835543eaa416f047785ddc1ade0b6f044eba9c4ea060aef444085bbc3f5a7802ddb8c20043e7ac57106d6bb5c4166a17350f9a822d4101e0b01064085af41b7a08ef29ff9c0dc1ac26dcb20f47b5c61002723b0480826242eee641f4ca8a94c41556a5112177715c610028e7104c085ddc15ee641f0f7b822741556))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5d9a0818af836bb316d5704c757662f9a17ad72ecc2e3553b216a57cec617673cd21eeefcecc28cdd3b21fa57d6ca4863d3b309cf490c6a7679cb20a3305faac565bdb20e35051a89ac5dcb20cc70bc38265c113aead8ef6cc7cf59db21fbd0709b6b639db31f3d5394b9b6410fa1fbf5804b2563cdb3c6d904d7b73a38db39ad96d6cbeb662fde0e23231976b673cd2c958cd6cc5f6595b1ead9845e90a0c3f65cad9c96c82a742d3a1f0f74908333b25b308bd0fd9a15658ab292190f898224c19260a9306c78273c113ad4d905a1b0d241b65d4d9860085a24163a75772509af2041696082b071587eac3cd60b6b0bf58246c3f36095b0583a0d64193e09b9067a9684cbe1a44832553bad64128217870b6f8379c183a17ed0f788202411ba0bc9049e85f2414ba5e6f06a4b97a5d941eb5986009684d86925f0d2553826cc2f0e09410bea82e9c141208a4c1ace9ca42f72620f6e8887b547982c3492e3fa0284168e09b3395485b7c2f0e17d5714071566127e9218c2ace6564127e094f4f2ca67c332b3c95906c7ab964139dc959d394a89641c3a9c08d8acc20054e520a810fdba79a5dcb2921906b287995f7e29e59870ea8963dcb30a35490c6b96723d26daee72cc21a418d20a6906678253c3d9e0a3305abbbca43f1e0a7705a78273c135accc9492ca48641aca1e650b27a6c843c9d9259853b82d3cbf75a259d394a5ac384b30c01045e834d4196a0ab50b5a824dc181e1f2f04ef87afc10fed8c9704ca6324155a16ad0f56832fc3e7e174f642c87e9510b20ceee42cfc16510b30e2328e37c16619de91e9044e82c749426bc8105a587eac3cd6095b0583abe650b320cc6d7ccc5a244d62c39959cc82f242e520831238f859741ae2093d046e822b419ce17870fb385b341c2216513e738387b67330a510b668239c108e17473b7e70e6610ba093d046eb56642f920d490b6e87aa416e61ed5050a962341c3dd5998b4482f24106208ad0673a16662f0e0a6729546e6663e7ad9110bf4b744418fa1ed50f41831e43fc5b19984009c73cf40616eb0f75827ac1bd6164b04a582d2c2e960a4b05f582a6c120e0c1b04ad826ac975e4a2f7e50837c43daa170905b8831141702165906126aa674e528918e54cc3004117a0d69067482ba411ae0ad704bb82ddc165e08af0bd7bd264179e430f1528989ddfdc2084efa4cc2d942d121f3906138389c2f0e0a47066387d1c4d629099055685ab43d5a16b10f5782abc1062556705e4642679cd2084ef04cc3004117a1e8504c2b3c6419d20ae90b7482b5c16ee8188e78cc30042d1287190f20833242f1e1f77538cc2d958e33089d7c7461c67d6320a3704ef824fd3cd2176ef58cf91a516329269047762c66180216897a8c859043dc21fe104088355c18ee1ed706eb82d942eaea72967348388c155a57d2fa8cf9464126e1fb74f3485b5bca33a7290519bc46416ca500d12d785ddc2fde0cef7d34826b512330b1d4e047c466117a1fb3670c835f43de60d8f0bf78327d98d20e23070ebe6242d5a1ead218373866180208bd750c832d4156a0c0f04df833bc1c3e0e23614487cfc3d5ace690ba77a8672432088f04f7a65a5dcd20e1d04d6be6232433a72905fab402520e1c219ec88af28304330c010b4482fd505d2f521617482ab42d5a1ead62f4826c43f620c710b648255c1aee17f70fc087ddc2e1e0d0f04c2b1fa5c0320cf70b28a9ca418625132c80cc33d48d05e019d2f4859dd4e521fa5058e9804c9426bee11528af20416961fab0bf58296c12b60b075e50b7c442dedc7e9d39482d0c5f020c170bc382d1c2f8e09a70b3b87e94b60660132509af20416961fab0bf58296c12b60b074af485ee5b222dd111d2087b5579420be50b6285bdb2bd3611f067b797a73d42b4a0d2f4ec7a42cedc5e98b4487ecd4e52907106ce82e743f3a1f730fbf879fc8206a1e8d8f4c7e95b22291e9858eafb8454a1a1e98600a9ca595d20bc304118be04182e0a17068b85e1c108e09470fb382b9c3c8edae90b28821457f02094105869369bb5d3a729065885b342fa2667ee574e9ca5ff120a670bc38339c18627978f174c3004c4d2570ce174f73a5d9d182e9d3948283c2d7e9070ee74c7d5c125ef408f674fd3a4136209570bfba83a3e9d3a729483885adc111e083f673482b3b89d317f70647a83a3f1d30c010b4485f6532d209b1056485b2412ae0d770bfb8323c3f02c0e95074f39a42cedc0e9845ea9ca4155a16ad0f5685c3c1a1e5f8d5cb4bada414ce096706b385e1c2c8e0947060b8215c2f2e0d2712d09c6b4d539eb69845e87ecd4e520c8d19c082bd416fa0c17050b8385c2f0e0847052385f1c184e0997055385c9c14ae1eb905dc896842f3217b305d98794c2fe6178b05c58bf4372d3a7290b289c11b32d39e690bb2830dc17ee0d2f061fa45a59cd20d4ec8b4e9ca4155a16ad0f5687f7c2fbe0e23257aaaa033cd30a3357347b9a74e52b120d734e9ca5a011ce69fd3482615ccd2172f06ef82c75f891e669e928834d4115e0b1d51d47e9a74e520bf57934834d41a6e0a0f04578377d1b51f269ee3485cbc163aac68c934e9ca41a6a0d370507822bc1bbe1fbf5804771a6163aa4697cc4b7e2358d3f9897e24731a6117a1fb30449831dc16ca0e231c25791a63eaef408d234c20054e52dfa90b4087b8413c20957049b85adc3f6e0e010b80b81a4130ab0090b6b781a74e52ffa90b6bba805a011ffa98beca9ca5b811dfa9eed485f64130ae4c951d4b2ea43f120a770fd29907c15561eab0b2582d2c117617bb0483826ec3df62a5137db72ea74e528a81051985d5c139e16770567a70234753a729069b8283c2d7e1fbf7e04776a74e52b5a9069a834dc141e8da98fdfac02411ddb5a9d394ae6a5f31209b106ab8303c1b1eb0090bbb6e6a7c992c9a906ab87b5c16cac548e4d4e9ca56412a1a904d88223c1b1e0b652c3f686a77f124827051982d941c46aea9054785ffd4411aea9860085a254e520a31486487ec410e20c710bc7aeaa41b4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1e9ed3bcc30042d1208bd0fd9b25e41b920de50b1b87fdc2e5e0bdf059f823cc8e1a3303070185f44d37a0b52c1bcc353d92f1fd79e4bc858dc2e5e0bdf069f82cfd8e31cd79860085a243f66c9790f72837942c6e1ff70b9782f7c170e0ca704a0833642e09e979e4bcaa5e614d20d4ee4bcf85e4175e166f5aecb2a6414d2084ef0bcc30042d12ffb90520859043dc21fe1040883044142209c906ab8335c146e1eb7043b831dc1882b5d96d3cbd0a59cd21756ed3ce9ca4155a16ad0f56832dc3e6ea27917c08305c2f0e0b470658689e750f208bd539482d9419620b470ba387d1c4a02178704238291c19ce0c1704738389c2d72d87905be82bd42c860cacec3cc22f414ea0c030f666a1e780f20a3506ea8799415620b470bc38209c194eac80e03ce9ca4113a9a28ffdce7ee41c1e09bf612c67ee63e7a92b90bde87ef41c26097306b985edc131e0b8f05ffacae4146261e179dc833fdabb20d7f0f5687b3d3cd293b8f9dcc5ab4be3a0b4361dc64ee617de1fa54f9882fbb8773edb94f3482fbc3d86a72936d6a7023db7309c305f782d943d9e171d7cdcbdae4b39a0a4b32d68592c15ba6168fcdcc22f54e520da50bd291fac15be0c5f06199a98c98c626b106138389cf04a1787052385acc12a60ba7060b8215c10ce0b7d0f6c9398bed730801269685cf4167a6817056e82eaccb5a164b055582b6c15120c890bb8835b417021f2105066cae6130a9e6905f764ae7f97209855aec8323c1bfe85d8fe5ce70e4155a16ad0f56826b41b5aa8b97c5ca08e52972a4b90567652e789721677525cc29a5d171c4b9f45c829a5d471f8b984ab85adc116ee5d90b9b7a2e6146688b8d45cc35dc1b5e9dd8c45cc30042d12963904d8821c414e216c90bfb8283c2f1e1677068785c3d4e321f770fd2b8ce47dd20a4b06a58592c1696081b0b2d85fac160e089d5394a0864146a0d650f3285bdc13ee4baf067ba40644fc1e339844e96c0d4e5275777f7095f8c54a2bc81049c834e416961fab0fcd8256c160eb999067aa38e542720de705f385e1c108e0997050b8315ce4fa2f8112d085bdc1766b1990619827db42730c1d0ff6830cc11ba09f754909e80c2cba0a5d2f378edbb1c730d650f3285bdd633209f6cb1cfe8e50c72e5d90bffae8e30c730aff5d1c7e8e616feba39cd1cb28e4159d9a39e51cba8e6119ee5d90fa7728e73cd2aa990fbf879fc113aa729410c9040c146a2be0c11cc3274191e177f72ec859fb3873ef2905faaaf6570720ab70f878323c157e0dff1aa08333d3cd209bb6d1487bbb7073a8390b2482d5c163aa468d41cc28cd7bb2d039040787b7dfbb1d039f7ec837dc127e094f4f3485dbcdf761fa50b258596c42adefd9d234bdf641b1ece6904e77df66c97ea729673482b3d999292196804bb9642d4a0d650f328593dc7e21e4ed5ecc20043e7aa72906c082da42ed21f570f3b835dc125e09af73947f7679cd20b4edeecc26c412aec4e8ceecc5ab43d5a0dad0b57b5764195d) (ReplayFast.packedGroup 4 0xc9790bb2830dc17ee0d2f0b978377c187e0d3f410287a14130a0d850b6a835543eaa0cd541bca0415dd12171d7934604162d121fb35394b25e42dca172f05ef82cfd040a1e8504c28307c3ede0aad0b5687ab43fbe17df06188594419620b470ba387d1c2f0e084705238305d9af208a707138ab0509018205e4bcb9014146aa97964bc8353df00a0aad0b5687ab43fbe17df044eb2be3c80be9790518a201506f2f805e4bc85d94186e0bf70697830fc1a7ece68c402f25e4155a16ad0f5687f7c2fbefd790fb7b25e545f20b4377fc87e941a9deff9c1bc82274163aa72964bc830dc2c6e0bf70ffb834bc2e5e0ddf05ef82cfd79020b4b17c082f0c82060e2b0fd582dac3f36095b05838305c142e0e170bc38211c148e1f670ff385e9c2d8e16890fd985f7592f20dc90bb2830dc2c6e0bf70ffb834bc2e5e0ddf05ef830fc167e1749047987d74eaeedef9060f859446606dae90be887cb4f5cddef98b4487ecd92f217650f72830dc2c6e0bf70ffb834bc2e5e0ddf05ef830fc1a7ed9116e8887b55efa280a10f2f72be74e52c9790b1b87fdc2e5e0bdf059fbd76345f383790fd282c754e52c9790bb2830dc2c6e0bf70ffb834bc2e5e0ddf05ef830fc1a7e0b3f7f709284cc0262a515e4082d2c3f5617eb052d8256c160e089d63589040dc1220a670b3385e1c108e0b8706638305c114e1e977174838d42f66a779060fb08648972))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b87 : f 87 = true) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [27, 65, 85, 86, 97, 106, 113, 123, 128, 136, 145, 152, 175, 176, 193, 201, 212, 215, 249] := by
    by_contra hno
    have : (neg 13 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 76 ||| neg 87 ||| pos 88 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 27 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 175 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h27, h65, h85, h86, h97, h106, h113, h123, h128, h136, h145, h152, h175, h176, h193, h201, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R5.H2 := by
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
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b13 b32 b42 b43 b48 b53 b56 b61 b64 b68 b72 b76 b87 b88 b96 b100 b106 b107 b124


namespace Packed34Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xdfe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 61 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 61) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 61)) (b61 : f 61 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [122] := by
    by_contra hno
    have : (pos 61).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 122).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 122/2=61 by decide, show 122%2=0 by decide] at ek; simp [b61] at ek

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R3.H2 := by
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
  have result := Packed34Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L3Data.link m sz extraU0 extraU1)
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed34Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 13 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 13) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 13)) (b13 : f 13 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [26] := by
    by_contra hno
    have : (pos 13).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 26).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 26/2=13 by decide, show 26%2=0 by decide] at ek; simp [b13] at ek

end Packed34Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L4Proof : Packed34Bank.R2.H2 := by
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
  have result := Packed34Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L4Data.link m sz extraU0 extraU1)
  have b13 : CertH5.Sinz.extAssign p w 13 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, true, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b13


namespace Packed34Bank.L5Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed34Bank.L5Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L5Proof : Packed34Bank.R1.H2 := by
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
  have result := Packed34Bank.L5Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L5Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L5Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed34Bank.L6Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed34Bank.L6Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L6Proof : Packed34Bank.R0.H2 := by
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
  have result := Packed34Bank.L6Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L6Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L6Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main (Packed34Bank.R2.main (Packed34Bank.R3.main (Packed34Bank.R4.main Packed34Bank.L0Proof (Packed34Bank.R5.main Packed34Bank.L1Proof Packed34Bank.L2Proof)) Packed34Bank.L3Proof) Packed34Bank.L4Proof) Packed34Bank.L5Proof) Packed34Bank.L6Proof)
